import CapillaryCM.Higher
import CapillaryCM.Full.MomentSpaces
import CapillaryCM.Rank

/-! # Closedness on the compact parameter set

The limiting Hessian is initially only nonnegative. Smoothness follows
from the equation on a positive level set. The full rank theorem then
recovers strict convexity.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal Matrix.Norms.Elementwise
open CapillaryLp.DiskSpace (SmoothNear)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} {Φ : Y → E n → ℝ} {a : Y} {φ : E n → ℝ}

variable {α β : ℝ≥0} {v : FullDisk.Solution n R α}

theorem level_of_solution (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : Positive R φ) (hu : Normalized R k φ u) (he : EqOn (FullDisk.lift v) u (disk n R)) :
    FullDisk.Level k 0 (weight k 0 φ) v := by
  have hs := FullDisk.strict_of_eq hR hu.cap (hu.pos (hk.trans hkn) hR) he
  refine ⟨?_,hs.pos,DiskSpace.weight_pos hkn hp _,fun x hx => ?_⟩
  · intro x hx b
    by_cases hz : b = 0
    · simp [hz]
    exact (hs.cap.pos x hx b hz).le
  rw [Real.rpow_zero,mul_one,← hu.area_eq hkn hx,area,area,mixedHess,mixedHess,
    disk_Hess_eq hR hs.cap.reg hu.cap.reg he hx]

theorem solution_of_level (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hα : 0 < α) (ha : α ≤ 1) (h : Data R k φ)
    (hv : FullDisk.Level k 0 (weight k 0 φ) v) :
    ∃ u, ContDiff ℝ ∞ u ∧ Solution R k φ u ∧ EqOn u (FullDisk.lift v) (disk n R) := by
  obtain ⟨u,hu,he⟩ := extend_disk hR (hv.smooth hR hk hkn hα ha le_rfl
    (DiskSpace.smooth_weight hkn h.smooth _))
  have h3 : C3 R u := fun _ _ => hu.contDiffAt.of_le (by simp)
  have hc := FullDisk.lift_c2 hR v
  have hh := disk_Hess_eq hR h3.c2 hc he
  have hr : ConvexRobin R u := by
    refine ⟨h3,?_,?_⟩
    · intro x hx
      have hy := mem_disk.mpr hx.le
      rw [disk_deriv_eq hR hy (h3.c2.diff hy) (hc.diff hy) he,he hy,FullDisk.lift_robin hR _ _ hx]
    · intro x hx b
      rw [← form_Hess (h3.c2 x hx),hh hx,form_Hess (hc x hx)]
      exact hv.convex _ hx _
  have heq : EqOn (sigma k u) φ (disk n R) := by
    intro x hx
    apply (area_eq_iff hkn).mp
    have hg : area k u x = area k (FullDisk.lift v) x := by rw [area,area,mixedHess,mixedHess,hh hx]
    rw [hg,hv.eq x hx,Real.rpow_zero,mul_one]
  have hp : Positive R u := fun _ hx => (hv.pos _ hx).trans_eq (he hx).symm
  have hs : Smooth R u := fun _ _ => hu.contDiffAt
  exact ⟨u,hu,⟨hs,h.full_rank hR hk hkn hs hr hp heq,heq⟩,he⟩

structure LimitEquation (k : ℕ) (φ : E n → ℝ) (v : FullDisk.Solution n R α) : Prop where
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 (FullDisk.lift v) x b b
  nonneg : ∀ x ∈ disk n R, 0 ≤ FullDisk.lift v x
  steiner : Steiner R (FullDisk.lift v)
  eq : EqOn (area k (FullDisk.lift v)) (weight k 0 φ) (disk n R)

theorem LimitEquation.positive (h : LimitEquation k φ v) (hp : Positive R φ)
    (hkn : k ≤ n) (hv : Positive R (FullDisk.lift v)) : FullDisk.Level k 0 (weight k 0 φ) v :=
  ⟨h.convex,hv,DiskSpace.weight_pos hkn hp _,
    fun x hx => by rw [Real.rpow_zero,mul_one,h.eq hx]⟩

theorem LimitEquation.top (h : LimitEquation n φ v) (hn : 0 < n) (hR : 0 < R)
    (hp : Positive R φ) : FullDisk.Level n 0 (weight n 0 φ) v := by
  have hc := determinant_rank (FullDisk.lift_c2 hR v) (FullDisk.lift_robin hR v) h.convex
    (fun x hx => (hp _ hx).trans_eq ((area_eq_iff le_rfl).mp (h.eq hx)).symm)
  exact h.positive hp le_rfl (steiner_positive hn hR hc h.steiner)

theorem LimitEquation.translate (h : LimitEquation k φ v) (hR : 0 < R)
    (hp : Positive R φ) (hkn : k ≤ n) (ha : α ≤ 1) (L : E n →L[ℝ] ℝ)
    (hv : Positive R (FullDisk.lift v - ⇑L)) :
    ∃ w : FullDisk.Solution n R α, EqOn (FullDisk.lift w) (FullDisk.lift v - ⇑L) (disk n R) ∧
      FullDisk.Level k 0 (weight k 0 φ) w := by
  obtain ⟨z,hz⟩ := FullDisk.bundle_c3 ha (fun _ _ => L.contDiff.contDiffAt) (linear_robin R L)
  have he : EqOn (FullDisk.lift (v-z)) (FullDisk.lift v - ⇑L) (disk n R) := by
    rw [map_sub]
    intro x hx
    rw [Pi.sub_apply,Pi.sub_apply,hz hx]
  have hc := FullDisk.lift_c2 hR v
  have hw := FullDisk.lift_c2 hR (v-z)
  have hd : C2 R (FullDisk.lift v - ⇑L) :=
    fun x hx => (hc x hx).sub L.contDiff.contDiffAt
  have hh (x) (hx : x ∈ disk n R) :
      Hess (FullDisk.lift (v-z)) x = Hess (FullDisk.lift v) x := by
    rw [disk_Hess_eq hR hw hd he hx,Hess_sub (hc x hx) L.contDiff.contDiffAt,linear_hess,sub_zero]
  refine ⟨v-z,he,?_,fun _ hx => (hv _ hx).trans_eq (he hx).symm,DiskSpace.weight_pos hkn hp _,?_⟩
  · intro x hx b
    rw [← form_Hess (hw x hx),hh _ hx,form_Hess (hc x hx)]
    exact h.convex x hx b
  intro x hx
  rw [Real.rpow_zero,mul_one,← h.eq hx,area,area,mixedHess,mixedHess,hh _ hx]

/-- Apply the full rank theorem to the positive translate, then undo the
translation. The original limit has vanishing horizontal moments. -/
theorem LimitEquation.recover (h : LimitEquation k φ v) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hα : 0 < α) (ha : α ≤ 1) (hd : Data R k φ)
    (L : E n →L[ℝ] ℝ) (hp : Positive R (FullDisk.lift v - ⇑L)) :
    ∃ u, Normalized R k φ u ∧ EqOn u (FullDisk.lift v) (disk n R) := by
  obtain ⟨z,hz,hl⟩ := h.translate hR hd.pos hkn ha L hp
  obtain ⟨w,_,hw,he⟩ := solution_of_level hR hk hkn hα ha hd hl
  have hh : EqOn (w - ⇑(-L)) (FullDisk.lift v) (disk n R) := by
    intro x hx
    rw [Pi.sub_apply,he hx,hz hx,Pi.sub_apply,show (-L) x = -L x from rfl,sub_neg_eq_add,
      sub_add_cancel]
  exact ⟨_,⟨hw.translate (-L),h.steiner.congr hh.symm⟩,hh⟩

theorem LimitEquation.recover_top (h : LimitEquation n φ v) (hR : 0 < R)
    (hn : 1 ≤ n) (hα : 0 < α) (ha : α ≤ 1) (hd : Data R n φ) :
    ∃ u, Normalized R n φ u ∧ EqOn u (FullDisk.lift v) (disk n R) := by
  obtain ⟨u,_,hu,he⟩ := solution_of_level hR hn le_rfl hα ha hd (h.top hn hR hd.pos)
  exact ⟨u,⟨hu,h.steiner.congr he.symm⟩,he⟩

omit [NormedSpace ℝ Y] in
theorem slice_limit {s : ℕ → Y} (hs : Tendsto s atTop (𝓝 a)) (F : Y → E n → ℝ)
    (hc : ContinuousAt (Function.uncurry F) (a,x)) :
    Tendsto (fun i => F (s i) x) atTop (𝓝 (F a x)) :=
  hc.tendsto.comp (hs.prodMk_nhds (tendsto_const_nhds (x:=x)))

theorem Path.limit (h : Path R k S Φ) (hR : 0 < R) (hkn : k ≤ n)
    {s : ℕ → Y} {V : ℕ → FullDisk.Solution n R α} (ha : a ∈ S)
    (hs : Tendsto s atTop (𝓝 a)) (hz : Tendsto V atTop (𝓝 v))
    (hm : ∀ i, Steiner R (FullDisk.lift (V i)))
    (hU : ∀ i, FullDisk.Level k 0 (prescribed k Φ (s i)) (V i)) :
    LimitEquation k (Φ a) v := by
  refine ⟨?_,fun _ hx => ge_of_tendsto (FullDisk.lift_limit hz hx)
    (Eventually.of_forall fun i => ((hU i).pos _ hx).le),?_,?_⟩
  · intro x hx b
    have hc : Continuous (fun B : Bil n => B b b) := by fun_prop
    exact ge_of_tendsto ((hc.tendsto _).comp (FullDisk.D2_limit hR hz hx))
      (Eventually.of_forall fun i => (hU i).convex _ hx b)
  · apply FullDisk.mem_domain.mp
    have hc : IsClosed (FullDisk.domain n R α : Set (FullDisk.Solution n R α)) :=
      FullDisk.momentSpace_closed _ _
    exact hc.mem_of_tendsto hz (Eventually.of_forall fun i => FullDisk.mem_domain.mpr (hm i))
  intro x hx
  have hg := slice_limit hs (prescribed k Φ) (h.estimates.near hkn ha hx).self_of_nhds.continuousAt
  apply tendsto_nhds_unique (FullDisk.area_limit hR hz hx k)
  apply hg.congr
  intro i
  rw [(hU i).eq x hx,Real.rpow_zero,mul_one]

end CapillaryCM
