import CapillaryCM.Surface.Translation
import CapillaryCM.Minkowski.SupportEquation

/-! # Positive support after horizontal translation
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Minkowski

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open Matrix CapillaryCM.Round CapillaryCM.Surface

variable {a₁ b₁ : E n} {c : ℝ}

theorem Prescribed.shift (h : Prescribed θ Φ u) (L : E n →L[ℝ] ℝ) :
    Prescribed θ Φ (u-⇑L) := by
  refine ⟨h.toStrictSupport.shift L,fun x hx => ?_⟩
  rw [translated_tensor (h.reg _ hx),h.equation _ hx]

theorem positive_support (hθ : Nonobtuse θ) (hn : 0 < n)
    (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hb : BalancedOnCap θ Φ) :
    ∃ v, Prescribed θ Φ v ∧ Positive (radius θ) v ∧ ContDiff ℝ 3 v ∧
      DiskSpace.Regular (radius θ) (Regularity.exponent n) 3 v := by
  obtain ⟨u,hu,hd,_⟩ := support_exists hθ hn hΦ hp hb
  have hs := hu.shift (fderiv ℝ u 0)
  exact ⟨_,hs,hu.positive hn (radius_pos hθ.angle) hθ.radius_le,hd.sub
    (fderiv ℝ u 0).contDiff,hs.cubic hn hθ.angle hΦ⟩

end CapillaryCM.Minkowski
