import CapillaryCM.Rank.Acute

/-! # The rank theorem in the chart used for the continuity argument
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

open Matrix

theorem toRound_convex (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hc : ∀ x ∈ disk n (Real.tan θ), ∀ b, 0 ≤ D2 u x b b)
    (hz : z ∈ disk n (radius θ)) (b : E n) : 0 ≤ formAt (toRound u) z b b := by
  obtain ⟨x,hx,rfl⟩ := (changeChart_bijOn n hθ).surjOn hz
  obtain ⟨a,ha⟩ := transition_onto (north_region x) b
  have he := localLift_D2 (north_region x) (toRound_reg hθ (by simp) hu (changeChart_region hθ hx)) a a
  rw [north_toRound,ha] at he
  exact nonneg_of_mul_nonneg_right ((hc _ hx a).trans_eq he) (multiplier_pos (north_region x))

theorem toRound_sigma (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hx : x ∈ disk n (Real.tan θ)) (hk : k ≤ n) :
    scaledSigma k 0 (tensorMat (toRound u) (changeChart x)) = sigma k u x := by
  have he := localLift_sigma (north_region x)
    (toRound_reg hθ (by simp) hu (changeChart_region hθ hx)) hk
  rw [north_toRound] at he
  exact he.symm

theorem toRound_rescale (u : E n → ℝ) (x : E n) :
    rescale (toRound u) (changeChart x) = u x / w x := by
  have he := (multiplier_eq (north_region x)).symm.trans (north_multiplier x)
  rw [north_transition] at he
  rw [rescale,toRound_eq,← he]
  have := w_pos x
  have := scale_pos (changeChart x)
  field_simp

end CapillaryCM.Round
