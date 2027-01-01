import CapillaryCM.Existence

/-! # The capillary Christoffel–Minkowski problem

The elementary symmetric function is unnormalized.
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

/-- Theorem 1.3. The only ambiguity is horizontal translation. -/
theorem theorem_1_3 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (h : GeneralData θ k Φ) :
    ∃ Γ, Realizes θ k Φ Γ ∧ ∀ Λ, Realizes θ k Φ Λ →
      ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  obtain ⟨φ,_,he⟩ := h.extend hθ
  obtain ⟨u,hu⟩ := theorem_1_3_chart hθ hk hkn h he
  have hs := hu.toSolution.realizes (by omega) hθ hkn.le he
  exact ⟨_,hs,fun _ => unique_translation hθ (by omega) hk hkn.le hs⟩

end CapillaryCM
