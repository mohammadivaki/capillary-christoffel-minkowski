import CapillaryCM.Ghomi

/-! # The image of the gradient in Theorem 2.5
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

theorem direction_image (n : ℕ) (hθ : Acute θ) :
    direction '' disk n (Real.tan θ) = directions n θ := by
  rw [← (translated_bijective n θ).image_eq,← (zeta_bijective n hθ).image_eq,image_image]
  simp_rw [zeta_rhs hθ]

theorem homogeneous_regular (hs : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (homogeneous u) (direction x) := by
  have hv : verticalPart n (direction x) ≠ 0 := by
    simp [verticalPart,direction,normal,(w_pos x).ne']
  have ht : ContDiffAt ℝ ∞ (fun p => (verticalPart n p)⁻¹ • horizontalPart n p) (direction x) :=
    ((verticalPart n).contDiff.contDiffAt.inv hv).smul (horizontalPart n).contDiff.contDiffAt
  have he : ContDiffAt ℝ ∞ u ((verticalPart n (direction x))⁻¹ • horizontalPart n (direction x)) := by
    rwa [homogeneous_point]
  exact (verticalPart n).contDiff.contDiffAt.mul (he.comp (direction x) ht)

theorem homogeneous_ray (u : E n → ℝ) {r : ℝ} (hr : 0 < r) (p : E (n+1)) :
    homogeneous u (r • p) = r * homogeneous u p := by
  rw [homogeneous,perspective,map_smul,map_smul,smul_eq_mul,mul_inv,← smul_assoc,
    smul_eq_mul,mul_right_comm r⁻¹,inv_mul_cancel₀ hr.ne',one_mul,mul_assoc]
  rfl

theorem homogeneous_image (hu : Cap R u) :
    gradient (homogeneous u) '' (direction '' disk n R) = sheet R u := by
  rw [image_image]
  exact image_congr (fun _ hx => homogeneous_gradient (hu.reg.diff hx))

/-- The boundary embedding and the bounding body in the gradient coordinates
of Theorem 2.5. Ghomi's argument applies to the immersion with
this boundary. -/
theorem theorem_2_5_chart (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hs : Smooth (Real.tan θ) u) :
    gradient (homogeneous u) '' directions n θ = sheet (Real.tan θ) u ∧
    CapillarySurface θ (gradient (homogeneous u) '' directions n θ) (solid (Real.tan θ) u)
      (outerNormal (Real.tan θ) u) ∧
    IsEmbedding (fun x : sphere (0:E n) 1 => gradient (rimHomogeneous (Real.tan θ) u) x) ∧
    horizontal '' (frontier (footprint (Real.tan θ) u)) = sheet (Real.tan θ) u ∩ ground n := by
  have hi : gradient (homogeneous u) '' directions n θ = sheet (Real.tan θ) u := by
    rw [← direction_image n hθ,homogeneous_image hu]
  rw [hi]
  refine ⟨rfl,?_⟩
  have he := embedded_boundary hn hθ.tan_pos hu hs
  have hf := he.image
  rw [he.frontier] at hf
  exact ⟨ghomi_cap hn hθ hu hs he,he.embedding,hf⟩

end CapillaryCM
