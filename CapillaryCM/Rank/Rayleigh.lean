import CapillaryCM.Rank.Estimate

/-! # Viscosity supersolutions on a geodesic ball

Rayleigh's minimum and the singular set as in CapillaryLp.RankSingular,
RankViscosity and RankStrict. The hypotheses here are local.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

namespace BallEq

theorem null_of_not_pos (h : BallEq R k f u) (hx : x ∈ disk n R)
    (hp : ¬ PosAt u x) : ∃ a : E n, ‖a‖ = 1 ∧ D2 u x a a = 0 := by
  unfold PosAt at hp
  push Not at hp
  obtain ⟨b,hb,hb'⟩ := hp
  have he := le_antisymm hb' (h.nn x hx b)
  exact ⟨‖b‖⁻¹ • b,by simp [hb],by simp [he]⟩

theorem singular_compact (h : BallEq R k f u) : IsCompact (singularSet R u) := by
  let S := disk n R ×ˢ sphere (0:E n) 1
  let T := {p ∈ S | D2 u p.1 p.2 p.2 = 0}
  have hs : IsCompact S := (disk_compact n R).prod (isCompact_sphere _ _)
  have hc : IsClosed T := hs.isClosed.isClosed_eq h.reg.c2.contPair continuousOn_const
  have ht : IsCompact T := hs.of_isClosed_subset hc (fun _ hp => hp.1)
  have he : singularSet R u = Prod.fst '' T := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,ha'⟩ := h.null_of_not_pos hx.1 hx.2
      exact ⟨(x,a),⟨⟨hx.1,mem_sphere_zero_iff_norm.mpr ha⟩,ha'⟩,rfl⟩
    · rintro ⟨⟨y,a⟩,hy,rfl⟩
      exact ⟨hy.1.1,fun hp =>
        (hp a (unit_ne (mem_sphere_zero_iff_norm.mp hy.1.2))).ne' hy.2⟩
  rw [he]
  exact ht.image continuous_fst

theorem interior_null (h : BallEq R k f u) (hx : ‖x‖ < R)
    (he : D2 u x a a = 0) (b : E n) : D3 u x b a a = 0 := by
  have hm : IsLocalMin (fun y => D2 u y a a) x := by
    filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball (0:E n) R by simpa [mem_ball])]
      with y hy
    exact he.trans_le (h.nn y hy a)
  rw [← D_pair (h.reg _ (mem_disk.mpr hx.le)),hm.fderiv_eq_zero]
  rfl

theorem leastRadius_le (h : BallEq R k f u) (hx : x ∈ disk n R)
    (ha : metric x a a = 1) : leastRadius u x ≤ tau (support u) x a a := by
  refine csInf_le ⟨0,?_⟩ ⟨a,ha,rfl⟩
  rintro _ ⟨b,_,rfl⟩
  dsimp only
  rw [tau_support (h.reg.c2 _ hx)]
  exact div_nonneg (h.nn _ hx b) (w_pos x).le

theorem leastRadius_le_quotient (h : BallEq R k f u) (hx : x ∈ disk n R)
    (ha : a ≠ 0) : leastRadius u x ≤ radiusQuotient u (x,a) := by
  have hh := h.leastRadius_le hx (unit_normalize x ha)
  rw [tau_support (h.reg.c2 _ hx)] at hh
  have h₀ := metric_pos x ha
  have hr := Real.sqrt_pos.mpr h₀
  have hw := w_pos x
  have hd := D2_w_pos x ha
  refine hh.trans_eq ?_
  simp [radiusQuotient]
  field_simp
  rw [Real.sq_sqrt h₀.le,metric_eq]
  field_simp

theorem leastRadius_lower (h : BallEq R k f u) (hx : x ∈ disk n R) {s : ℝ} :
    s ≤ leastRadius u x ↔ ∀ b : E n, s * D2 w x b b ≤ D2 u x b b := by
  constructor
  · intro hs b
    by_cases hb : b = 0
    · simp [hb]
    exact (le_div_iff₀ (D2_w_pos x hb)).mp (hs.trans (h.leastRadius_le_quotient hx hb))
  · intro hl
    have hn : 0 < n := (Nat.zero_le k).trans_lt h.dim
    have ha : e (n := n) ⟨0,hn⟩ ≠ 0 := by simp [e]
    refine le_csInf ⟨_,_,unit_normalize x ha,rfl⟩ ?_
    rintro _ ⟨a,ha',rfl⟩
    change metric x a a = 1 at ha'
    rw [metric_eq,div_eq_iff (w_pos _).ne',one_mul] at ha'
    dsimp only
    rw [tau_support (h.reg.c2 _ hx),le_div_iff₀ (w_pos _)]
    simpa only [ha'] using hl a

theorem leastRadius_min (h : BallEq R k f u) (hx : x ∈ disk n R) :
    ∃ a : E n, ‖a‖ = 1 ∧ D2 u x a a = leastRadius u x * D2 w x a a := by
  have hn : 0 < n := (Nat.zero_le k).trans_lt h.dim
  let S := ({x} : Set (E n)) ×ˢ sphere (0:E n) 1
  have hs : IsCompact S := isCompact_singleton.prod (isCompact_sphere _ _)
  have he : S.Nonempty := ⟨(x,e ⟨0,hn⟩),rfl,mem_sphere_zero_iff_norm.mpr (by simp [e])⟩
  obtain ⟨⟨y,a⟩,⟨hy,ha⟩,hm⟩ := hs.exists_isMinOn he
    (h.reg.c2.quotient_cont (singleton_subset_iff.mpr hx))
  change y = x at hy
  subst y
  have hu : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha
  have hq : radiusQuotient u (x,a) ≤ leastRadius u x :=
    (h.leastRadius_lower hx).mpr (quotient_lower fun b hb => @hm (x,b)
      ⟨rfl,mem_sphere_zero_iff_norm.mpr hb⟩)
  exact ⟨a,hu,(div_eq_iff (D2_w_pos x (unit_ne hu)).ne').mp
    (le_antisymm hq (h.leastRadius_le_quotient hx (unit_ne hu)))⟩

theorem leastRadius_zero_iff (h : BallEq R k f u) (hx : x ∈ disk n R) :
    leastRadius u x = 0 ↔ ¬ PosAt u x := by
  constructor
  · intro hz hp
    obtain ⟨B,hB,hb⟩ := compact_posAt h.reg.c2 isCompact_singleton
      (singleton_subset_iff.mpr hx) (by rintro _ rfl; exact hp)
    have hl : B ≤ leastRadius u x := (h.leastRadius_lower hx).mpr (quotient_lower (hb x rfl))
    exact hB.not_ge (hl.trans_eq hz)
  · intro hn
    obtain ⟨a,ha,h₀⟩ := h.null_of_not_pos hx hn
    have hl := h.leastRadius_le_quotient hx (unit_ne ha)
    have hu : 0 ≤ leastRadius u x := (h.leastRadius_lower hx).mpr (by
      simpa only [zero_mul] using h.nn x hx)
    exact le_antisymm (by simpa [radiusQuotient,h₀] using hl) hu

theorem viscosity_inequality (h : BallEq R k f u) :
    ∃ C : ℝ, 0 ≤ C ∧ ViscosityInequality R k u C := by
  obtain ⟨C,hC,hb⟩ := h.test_bound
  refine ⟨C,hC,fun x hx ψ hc he hl => ?_⟩
  have hm := mem_disk.mpr hx.le
  obtain ⟨a,ha,h₀⟩ := h.leastRadius_min hm
  refine hb x hx ψ a ⟨hc,?_,ha,by rw [he,h₀],?_⟩
  · rw [he,h.leastRadius_lower hm]
    simpa only [zero_mul] using h.nn x hm
  · filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball (0:E n) R by simpa [mem_ball]),
      hl] with y hy hy'
    exact (h.leastRadius_lower hy).mp hy'

end BallEq

end CapillaryCM.FRT
