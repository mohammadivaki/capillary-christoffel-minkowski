import CapillaryCM.Minkowski.Uniqueness

/-! # Theorem 1.1 of the manuscript

The manuscript proves the smooth acute case again in §5. Its proof is in
`CapillaryCM.smooth_minkowski`. Here we also treat the right angle and C² data.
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

open scoped NNReal

/-- The nonobtuse capillary Minkowski theorem cited from Mei, Wang and Weng.
For uniqueness it suffices that the local parametrizations and the outer
normal field in these coordinates are of class C². -/
theorem theorem_1_1 (hθ : Round.Nonobtuse θ) (hn : 0 < n)
    (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hb : BalancedOnCap θ Φ) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ ∃ Γ K ν, Surface.FiniteSurface θ Γ K ν ∧
      Surface.Cubic α Γ ν ∧
      (∀ q ∈ unitCap n θ, 1 / Surface.gauss Γ ν (inverseNormal θ Γ ν q) = Φ q) ∧
      ∀ Λ, Minkowski.Realization θ Φ Λ → ∃ a ∈ ground n, Λ = (fun p => p+a) '' Γ := by
  obtain ⟨Γ,K,ν,hs,hc,he⟩ := Minkowski.existence hθ hn hΦ hp hb
  exact ⟨_,Regularity.exponent_pos n,Regularity.exponent_lt hn,Γ,K,ν,hs,hc,he,
    fun _ => Minkowski.uniqueness hθ hn ⟨K,ν,hs,he⟩⟩

end CapillaryCM
