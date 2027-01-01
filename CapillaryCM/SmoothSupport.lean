import CapillaryCM.Round.Center
import CapillaryCM.Round.Affine

/-! # Positivity in Lemma 4.6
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

/-- The first step in Lemma 4.6. For the quadratic integrand the moment
condition puts the minimizing point of Lemma 4.3 at the origin. -/
theorem Round.AffineRep.positive_at_center (he : Round.AffineRep θ (capSupport θ Γ ν) u)
    (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hb : BalancedOnCap θ (capSupport θ Γ ν)) : Positive (Real.tan θ) u := by
  intro x hx
  have hp := Round.steiner_pos hn ⟨hθ.1,hθ.2.le⟩ h hb ((zeta_bijective n hθ).mapsTo hx)
  rw [he.eq hx] at hp
  exact (div_pos_iff_of_pos_right (w_pos x)).mp hp

/-- The hypersurface in Theorem 2.5 with the normalization (4.2). -/
theorem Normalized.centered_surface (h : Normalized (Real.tan θ) k φ u) (hn : 0 < n)
    (hθ : Acute θ) :
    CapillarySurface θ (sheet (Real.tan θ) u) (solid (Real.tan θ) u) (outerNormal (Real.tan θ) u) ∧
    Round.AffineRep θ (capSupport θ (sheet (Real.tan θ) u) (outerNormal (Real.tan θ) u)) u ∧
    BalancedOnCap θ (capSupport θ (sheet (Real.tan θ) u) (outerNormal (Real.tan θ) u)) := by
  obtain ⟨hi,hs,_,_⟩ := theorem_2_5_chart hn hθ h.cap h.smooth
  rw [hi] at hs
  have he := support_chart hs hθ h.cap rfl
  exact ⟨hs,he,(balance_iff hθ (support_cont h.cap.reg) he).mpr h.steiner⟩

end CapillaryCM
