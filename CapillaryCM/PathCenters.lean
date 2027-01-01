import CapillaryCM.PathGeometry

/-! # The centers and the two endpoints of the homotopy
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open Center (Centered negInvPow)

variable {φ : E n → ℝ}

theorem path_centers (hn : 0 < n) (hR : 0 < R) (hk : 1 ≤ k)
    (hu : ContDiff ℝ ∞ u) (hv : ConvexRobin R u) (hp : Positive R u)
    (hm : MomentCondition R (inversePower k u)) :
    ∃ Z : unitInterval → E n, Continuous Z ∧ Z 0 = 0 ∧ Z 1 = 0 ∧
      ∀ t : unitInterval, Centered R factor sphericalDensity (negInvPow k) (join R u t) (Z t) := by
  let H (t : unitInterval) := join R u t
  have hc : Continuous (Function.uncurry H) := by
    change Continuous (fun p : unitInterval × E n =>
      (1-p.1.val) * model R p.2 + p.1.val * u p.2)
    have h₁ := (CapillaryLp.model_smooth (n:=n) R).continuous
    have h₂ := hu.continuous
    fun_prop
  have hψ := (Center.power_derivative hk).1
  have ha : Acute (Real.arctan R) :=
    ⟨Real.arctan_pos.mpr hR,Real.arctan_lt_pi_div_two R⟩
  have hh (t : unitInterval) :
      ∃! z, Centered R factor sphericalDensity (deriv (Center.pathEntropy k)) (join R u t) z := by
    have hr : ContDiff ℝ ∞ (join R u t) :=
      (contDiff_const.smul (CapillaryLp.model_smooth R)).add (contDiff_const.smul hu)
    have hex : ∃ z, Centered R factor sphericalDensity (deriv (Center.pathEntropy k))
        (join R u t) z := by
      rcases t.2.2.lt_or_eq with ht|ht
      · have hb := strict_cap_center (ψ:=Center.pathEntropy k) hn ha hr
        rw [Real.tan_arctan] at hb
        exact hb (join_strict hv ⟨t.2.1,ht⟩) hψ
      rw [ht,join_one]
      have hb := weak_cap_center (ψ:=Center.pathEntropy k) hn ha hu
      rw [Real.tan_arctan] at hb
      exact hb hv hp hψ
    obtain ⟨z,hz⟩ := hex
    refine ⟨z,hz,fun y hy => ?_⟩
    by_contra hne
    exact (hy.strict_min hR (factor_weight n) (area_weight n) hψ hr.continuous hz.1 hne).not_ge
      (hz.strict_min hR (factor_weight n) (area_weight n) hψ hr.continuous hy.1 (Ne.symm hne)).le
  choose Z hZ using fun t => (hh t).exists
  refine ⟨Z,Center.continuous_center hR (factor_weight n) (area_weight n)
    hψ.derivatives.1 hc (fun t => weak_support hn hR (join_weak hv t.2)
      (join_pos hR hp t.2) (Center.slice_cont hc t) (fun _ _ => rfl)) hZ,?_,?_,fun t =>
      (Center.path_centered (factor_weight n) hk).mp (hZ t)⟩
  · apply (hh 0).unique (hZ _)
    apply (Center.path_centered (factor_weight n) hk).mpr
    change Centered R factor sphericalDensity (negInvPow k) (join R u 0) 0
    rw [join_zero,endpoint_center]
    exact ⟨model_positive _ hR,model_moment _ _ _⟩
  apply (hh 1).unique (hZ _)
  apply (Center.path_centered (factor_weight n) hk).mpr
  change Centered R factor sphericalDensity (negInvPow k) (join R u 1) 0
  rw [join_one,endpoint_center]
  exact ⟨hp,hm⟩

theorem theorem_5_3_chart (hn : 0 < n) (hR : 0 < R) (hk : 1 ≤ k)
    (h : Compatible R k φ) : ∃ u Z, Homotopy R k φ u Z := by
  obtain ⟨u,hu,he⟩ := extend_disk (m:=⊤) hR (f:=root k φ)
    (fun x hx => (root_smooth k h.smooth h.pos _ hx).contDiffWithinAt)
  have hv := weak_congr hR h.robin
    (fun _ _ => hu.contDiffAt.of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)) he
  have hp : Positive R u := fun _ hx => (root_pos k h.pos _ hx).trans_eq (he hx).symm
  have hm : MomentCondition R (inversePower k u) := by
    refine h.balance.congr ((inverse_root hk h.pos).symm.trans ?_)
    intro x hx
    rw [inversePower,inversePower,support,support,he hx]
  obtain ⟨Z,hZ,h₀,h₁,hz⟩ := path_centers hn hR hk hu hv hp hm
  have hz' (t) := (centered_inv_iff _ _ _ _).mp (hz t)
  refine ⟨u,Z,he,hu,hZ,h₀,h₁,fun t => (hz' t).1,fun t => ?_⟩
  exact compatible_inverse hR hk (smooth_gap (join_smooth (fun _ _ => hu.contDiffAt) t) _)
    (weak_gap (join_weak hv t.2) _) (hz' t).1 (hz' t).2

end CapillaryCM
