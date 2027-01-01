import CapillaryCM.Rank.Spherical

/-! # The interior strong minimum principle

On smaller coordinate balls we use the proof of CapillaryLp.RankBarrier,
RankCompare, RankHopf and RankStrict. The comparison at the boundary
of the spherical cap is carried out separately with geodesic distance.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

namespace BallEq

set_option maxHeartbeats 600000 in
theorem spherical_barrier_exists (h : BallEq R k f u) (hC : 0 ≤ C)
    (hr : 0 < r) (hs : closedBall c r ⊆ disk n R) :
    ∃ A : ℝ, 0 < A ∧ SphericalBarrier k u C A r c := by
  let S := closedBall c r ∩ {y | r/2 ≤ ‖y-c‖}
  have hS : IsCompact S := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hl := h.linear_cont.mono (show S ⊆ disk n R from fun _ hy => hs hy.1)
  have ha : ContinuousOn (fun y => y-c) S := (continuous_id.sub continuous_const).continuousOn
  have ho : ContinuousOn (fun y => outer (y-c) (y-c)) S := fun y _ =>
    (cont_outer (continuousAt_id.sub continuousAt_const)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hd : ContinuousOn (fun y => symOuter (drift y) (y-c)) S := fun y _ =>
    (cont_symOuter (drift_cd _).continuousAt
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hg : ContinuousOn (fun y => rootNorm y (y-c)) S := by
    exact ((w_smooth.continuous.continuousOn.pow 2).mul
      ((ha.norm.pow 2).add ((continuousOn_id.inner (𝕜 := ℝ) ha).pow 2))).sqrt
  obtain ⟨b,hb,hb'⟩ := compact_positive hS (hl.clm_apply ho) (fun y hy =>
    h.linear_pos (hs hy.1) (norm_pos_iff.mp ((half_pos hr).trans_le hy.2)))
  obtain ⟨B,hB⟩ := hS.bddAbove_image (hl.clm_apply ((continuousOn_const (c := (1:Mat n))).add hd))
  obtain ⟨M,hM⟩ := hS.bddAbove_image hg
  obtain ⟨A,hA,he⟩ := barrier_parameter (B:=B) hb hC M
  refine ⟨A,hA,fun x hx hx' => ?_⟩
  have hm : x ∈ S := ⟨mem_closedBall.mpr (by rwa [dist_eq_norm]),hx⟩
  have hlower : b ≤ linear k u x (outer (x-c) (x-c)) := hb' _ hm
  have hupper : linear k u x (1 + symOuter (drift x) (x-c)) ≤ B := hB ⟨x,hm,rfl⟩
  have hv : rootNorm x (x-c) ≤ M := hM ⟨x,hm,rfl⟩
  have hp := gaussian_pos A c x
  rw [barrier_gradient hA,barrier_contraction]
  calc
    _ ≤ gaussian A c x * (C * (1+A*M)) := by
      unfold barrier
      have hh := mul_le_mul_of_nonneg_left hv (mul_pos hA hp).le
      linarith only [mul_le_mul_of_nonneg_left hh hC,
        mul_nonneg hC (Real.exp_pos (-A*(r^2/2))).le]
    _ < gaussian A c x * (A^2*b - A*B) := mul_lt_mul_of_pos_left he hp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left hlower (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hupper hA.le)) hp.le

theorem contact_of_min (h : BallEq R k f u) {t : ℝ}
    (hs : ‖c‖ + r ≤ R) (hx : ‖x-c‖ < r) (ha : ‖a‖ = 1)
    (hm : IsMinOn (gap t u v) (closedBall c r ×ˢ sphere (0:E n) 1) (x,a)) :
    offset t (gap t u v (x,a)) v x = leastRadius u x ∧
    ∀ᶠ y in 𝓝 x, offset t (gap t u v (x,a)) v y ≤ leastRadius u y := by
  have hb : ∀ᶠ y in 𝓝 x, offset t (gap t u v (x,a)) v y ≤ leastRadius u y := by
    filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball c r by
        rwa [mem_ball,dist_eq_norm])] with y hy
    refine (h.leastRadius_lower (ball_subset_disk hs hy)).mpr (quotient_lower ?_)
    intro b hb
    have hl := @hm (y,b) ⟨hy,mem_sphere_zero_iff_norm.mpr hb⟩
    change t * v y + gap t u v (x,a) ≤ radiusQuotient u (y,b)
    exact le_sub_iff_add_le'.mp hl
  refine ⟨le_antisymm hb.self_of_nhds ?_,hb⟩
  have he : offset t (gap t u v (x,a)) v x = radiusQuotient u (x,a) := by
    change t * v x + (radiusQuotient u (x,a) - t * v x) = _
    ring
  rw [he]
  exact h.leastRadius_le_quotient (ball_subset_disk hs
    (by rw [mem_closedBall,dist_eq_norm]; exact hx.le)) (unit_ne ha)

theorem compare_barrier (h : BallEq R k f u)
    (hr : 0 < r) (hs : ‖c‖ + r ≤ R)
    (hp : ∀ x : E n, ‖x-c‖ < r → PosAt u x) :
    ∃ A t : ℝ, 0 < A ∧ 0 < t ∧ ∀ x ∈ closedBall c r, ∀ b : E n,
      t * barrier A r c x * D2 w x b b ≤ D2 u x b b := by
  have hc := h.reg.c2
  obtain ⟨C,hC,hb⟩ := h.spherical_viscosity
  obtain ⟨A,hA,hB⟩ := h.spherical_barrier_exists hC hr (ball_subset_disk hs)
  obtain ⟨t,ht,hi⟩ := barrier_factor hc hA hr hs hp
  refine ⟨A,t,hA,ht,?_⟩
  intro y hy
  apply quotient_lower
  intro b hb'
  let S := closedBall c r ×ˢ sphere (0:E n) 1
  let v := barrier A r c
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hc' : ContinuousOn (gap t u v) S :=
    (hc.quotient_cont (ball_subset_disk hs)).sub
      (continuousOn_const.mul (fun p _ =>
        ((barrier_cd A r c p.1).continuousAt.comp continuousAt_fst).continuousWithinAt))
  have hyb : (y,b) ∈ S := ⟨hy,mem_sphere_zero_iff_norm.mpr hb'⟩
  obtain ⟨⟨x,a⟩,hx,hm⟩ := hS.exists_isMinOn ⟨_,hyb⟩ hc'
  apply sub_nonneg.mp
  refine le_trans ?_ (hm hyb)
  apply sub_nonneg.mpr
  have hx' : ‖x-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hx.1
  have ha : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp hx.2
  rcases hx'.eq_or_lt with he|hl
  · change t * barrier A r c x ≤ D2 u x a a / D2 w x a a
    rw [barrier_zero A he,mul_zero]
    exact div_nonneg (h.nn _ (ball_subset_disk hs hx.1) _) (D2_w_pos _ (unit_ne ha)).le
  rcases le_total ‖x-c‖ (r/2) with h1|h1
  · exact hi _ h1 a ha
  have hd := h.contact_of_min hs hl ha hm
  have hxR := (shift_norm x c).trans_lt ((add_lt_add_right hl _).trans_le hs)
  by_contra! hneg
  exact hB.no_test hC ht (sub_nonpos.mpr hneg.le) hxR h1 hx' hb hd

theorem hopf (h : BallEq R k f u)
    (hr : 0 < r) (hs : ‖c‖ + r ≤ R)
    (hp : ∀ x : E n, ‖x-c‖ < r → PosAt u x) (hx : ‖x-c‖ = r)
    (ha : a ≠ 0) (he : D2 u x a a = 0) :
    D3 u x (x-c) a a < 0 := by
  obtain ⟨A,t,hA,ht,hb⟩ := h.compare_barrier hr hs hp
  have hm : x ∈ closedBall c r := by rw [mem_closedBall,dist_eq_norm,hx]
  have hu := h.reg _ (ball_subset_disk hs hm)
  let F (z : E n) := D2 u z a a - t * barrier A r c z * D2 w z a a
  have hd := D2_diff_pair hu a a
  have hf := (cd2_diff (barrier_cd A r c x)).const_mul t
  have hg := D2_diff_pair (w_cd3 x) a a
  have hl : fderiv ℝ F x (x-c) ≤ 0 := by
    refine ball_min_direction (hd.sub (hf.mul hg)) hm fun y hy => ?_
    dsimp only [F]
    rw [he,barrier_zero A hx,mul_zero,zero_mul,sub_zero]
    exact sub_nonneg.mpr (hb _ hy a)
  unfold F at hl
  rw [fderiv_fun_sub hd (show DifferentiableAt ℝ (fun y => t * barrier A r c y * D2 w y a a) x from hf.mul hg),fderiv_fun_mul hf hg,
    show fderiv ℝ (fun y => t * barrier A r c y) x = _ from
      ((cd2_diff (barrier_cd A r c x)).hasFDerivAt.const_smul t).fderiv,
    barrier_zero A hx,mul_zero,zero_smul,zero_add] at hl
  simp [D_pair hu,-map_sub] at hl
  have hneg := mul_neg_of_pos_of_neg (D2_w_pos x ha)
    (mul_neg_of_pos_of_neg ht (barrier_normal hA hr hx))
  linarith only [hl,hneg]

theorem positive_near (h : BallEq R k f u) (hp : PosAt u c)
    (hy : ‖c‖ + ‖y-c‖ < R) : PosAt u y := by
  by_contra hn
  have hy' : y ∈ singularSet R u := ⟨mem_disk.mpr ((shift_norm y c).trans hy.le),hn⟩
  obtain ⟨x,hx,hm⟩ := h.singular_compact.exists_isMinOn ⟨y,hy'⟩
    (show ContinuousOn (fun z => ‖z-c‖) _ from (continuous_id.sub continuous_const).norm.continuousOn)
  have he : x ≠ c := fun he => hx.2 (he.symm ▸ hp)
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hs : ‖c‖ + ‖x-c‖ < R := (add_le_add_right (hm hy') _).trans_lt hy
  have hball : ∀ z : E n, ‖z-c‖ < ‖x-c‖ → PosAt u z := by
    intro z hz
    by_contra hn'
    have hz' : z ∈ disk n R := mem_disk.mpr ((shift_norm z c).trans
      ((add_le_add_right hz.le _).trans hs.le))
    exact hz.not_ge (@hm z ⟨hz',hn'⟩)
  obtain ⟨a,ha,ha'⟩ := h.null_of_not_pos hx.1 hx.2
  have hh := h.hopf hr hs.le hball rfl (unit_ne ha) ha'
  exact hh.ne (h.interior_null ((shift_norm x c).trans_lt hs) ha' _)

/-- The strong minimum principle for the least principal radius. -/
theorem strong_minimum (h : BallEq R k f u) (hx : ‖x‖ < R)
    (hz : leastRadius u x = 0) (hy : ‖y‖ < R) : leastRadius u y = 0 := by
  have h₀ := (h.leastRadius_zero_iff (mem_disk.mpr hx.le)).mp hz
  apply (h.leastRadius_zero_iff (mem_disk.mpr hy.le)).mpr
  intro hp
  let V := (singularSet R u)ᶜ
  have ho : IsOpen V := h.singular_compact.isClosed.isOpen_compl
  have hn : (ball (0:E n) R ∩ V).Nonempty := by
    exact ⟨y,by simpa [mem_ball],fun hh => hh.2 hp⟩
  have hc : closure V ∩ ball (0:E n) R ⊆ V := by
    intro y hy
    have hi : ‖y‖ < R := by simpa [mem_ball] using hy.2
    obtain ⟨z,hz,hzy⟩ := Metric.mem_closure_iff.mp hy.1 ((R-‖y‖)/2) (by linarith)
    rw [dist_eq_norm] at hzy
    have h1 := shift_norm z y
    rw [norm_sub_rev z y] at h1
    have h2 : z ∈ disk n R := mem_disk.mpr (by linarith [norm_nonneg (y-z)])
    have h3 : PosAt u z := Classical.byContradiction fun hp => hz ⟨h2,hp⟩
    exact fun hh => hh.2 (h.positive_near h3 (by linarith))
  have hm := (convex_ball (0:E n) R).isPreconnected.subset_of_closure_inter_subset ho hn hc
    (show x ∈ ball (0:E n) R by simpa [mem_ball])
  exact hm ⟨mem_disk.mpr hx.le,h₀⟩

end BallEq

end CapillaryCM.FRT
