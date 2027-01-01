import CapillaryCM.SphericalPath

/-! # The minimizing translation in Theorem 5.3
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {Z : unitInterval → E n}

def pathFunctional (θ : ℝ) (k : ℕ) (Φ : E (n+1) → ℝ) (t : unitInterval) (b : E (n+1)) :=
  capIntegral θ (Center.pathEntropy k ∘ pathSupport θ k Φ (fun _ => b) t)

theorem Homotopy.functional (h : Homotopy (Real.tan θ) k φ u Z) (hθ : Acute θ)
    (he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) (t : unitInterval) (b : E n) :
    pathFunctional θ k Φ t (horizontal b) =
      Center.functional (Real.tan θ) factor sphericalDensity
        (Center.pathEntropy k) (join (Real.tan θ) u t) b := by
  rw [pathFunctional,capIntegral_chart hθ,Center.functional]
  refine setIntegral_congr_fun (disk_compact n _).measurableSet (fun x hx => ?_)
  rw [chart_value,h.formula_at hθ he t b hx,mul_comm]
  rfl

theorem Homotopy.minimizes (h : Homotopy (Real.tan θ) k φ u Z) (hθ : Acute θ)
    (he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ))) (hk : 1 ≤ k)
    (t : unitInterval) (b : E (n+1)) (hb : b ∈ ground n) (hne : b ≠ horizontal (Z t))
    (hp : ∀ q ∈ unitCap n θ, 0 < pathSupport θ k Φ (fun _ => b) t q) :
    pathFunctional θ k Φ t (horizontal (Z t)) < pathFunctional θ k Φ t b := by
  obtain ⟨⟨y,r⟩,rfl⟩ := (ambient n).surjective b
  have hr : r = 0 := (vertical_component (y,r)).symm.trans hb
  subst r
  let R := Real.tan θ
  have hy : Center.Inside R (join R u t) y := by
    intro x hx
    have hh : 0 < pathSupport θ k Φ (fun _ => horizontal y) t (zeta (Real.tan θ) x) :=
      hp _ ((zeta_bijective n hθ).mapsTo hx)
    rw [← h.formula_at hθ he t y hx,support] at hh
    simpa only [zero_mul] using (lt_div_iff₀ (w_pos x)).mp hh
  have hz : Center.Centered R factor sphericalDensity (deriv (Center.pathEntropy k))
      (join R u t) (Z t) := (Center.path_centered (factor_weight n) hk).mpr
    ((centered_inv_iff _ _ _ _).mpr ⟨h.positive t,(h.compatible t).balance⟩)
  have hc : Continuous (join R u t) :=
    ((CapillaryLp.model_smooth (n:=n) R).continuous.const_smul _).add (h.regular.continuous.const_smul _)
  change _ < pathFunctional θ k Φ t (horizontal y)
  rw [h.functional hθ he,h.functional hθ he]
  exact hz.strict_min hθ.tan_pos (factor_weight n) (area_weight n) (Center.power_derivative hk).1
    hc hy fun e => hne (congrArg horizontal e.symm)

end CapillaryCM
