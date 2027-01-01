import CapillaryCM.Round.RimSpace
import CapillaryCM.Round.Tangent

/-! # Principal directions tangent to the boundary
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

/-- The endomorphism obtained by raising one index of τ. -/
def raisedForm (u : E n → ℝ) (x : E n) : E n →ₗ[ℝ] E n :=
  (scale x)⁻¹ • (formMap u x).toLinearMap

theorem raisedForm_pair (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    ⟪raisedForm u x a,b⟫ = (scale x)⁻¹ * formAt u x a b := by
  change ⟪(scale x)⁻¹ • formMap u x a,b⟫ = _
  rw [real_inner_smul_left,formMap_pair hu]

theorem raisedForm_symm (hu : C2 R u) (hx : x ∈ disk n R) :
    (raisedForm u x).IsSymmetric := by
  intro a b
  rw [real_inner_comm _ a,raisedForm_pair (hu _ hx),raisedForm_pair (hu _ hx),
    formAt,formAt,hu.symm hx,real_inner_comm a b]

theorem Represents.raised (he : Represents θ σ u) (hθ : Angle θ) (hu : C2 (radius θ) u)
    (hx : x ∈ disk n (radius θ)) (a b : E n) :
    tensor θ σ (modelPoint θ x) a b = roundMetric x (raisedForm u x a) b := by
  rw [he.tensor_eq hθ hu hx,metric_eq,raisedForm_pair (hu _ hx),formAt,altitude]
  field_simp [(scale_pos x).ne']

/-- By Lemma 2.4 the tangent space is invariant under the raised tensor. -/
theorem rim_invariant (hθ : Angle θ) (h : CapillaryFunction θ σ)
    (he : Represents θ σ u) (hu : C2 (radius θ) u) (hx : ‖x‖ = radius θ) :
    ∀ a ∈ rimSpace x, raisedForm u x a ∈ rimSpace x := by
  intro a ha
  have hh := lemma_2_4 hθ h hx (mem_rimSpace.mp ha)
  rw [hessian,translate_model,project_stereo,conormal_orthogonal hθ (mem_rimSpace.mp ha),
    mul_zero,sub_zero,he.raised hθ hu (mem_disk.mpr hx.le),
    metric_eq,stereoOblique,real_inner_smul_right,real_inner_comm x] at hh
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  exact mem_rimSpace.mpr ((mul_eq_zero.mp
    ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (scale_pos x).ne'))).resolve_left (inv_ne_zero hs.ne'))

theorem rim_principal_basis (hθ : Angle θ) (h : CapillaryFunction θ σ)
    (he : Represents θ σ u) (hu : C2 (radius θ) u) (hs : Strict (radius θ) u)
    (hx : ‖x‖ = radius θ) :
    ∃ (B : TangentFrame x) (l : RimIndex x → ℝ),
      ∀ i, 0 < l i ∧ raisedForm u x (B i) = l i • (B i : E n) := by
  have hm := mem_disk.mpr hx.le
  obtain ⟨B,l,hB⟩ := TangentFrame.diagonalize (raisedForm_symm hu hm)
    (rim_invariant hθ h he hu hx)
  refine ⟨B,l,fun i => ?_⟩
  have hi := hB i
  have hp := mul_pos (inv_pos.mpr (scale_pos x))
    (hs _ hm _ (Submodule.coe_eq_zero.not.mpr (B.orthonormal.ne_zero i)))
  rw [← raisedForm_pair (hu _ hm),hi,real_inner_smul_left,← Submodule.coe_inner,
    B.inner_eq_ite,ite_eq_left rfl,mul_one] at hp
  exact ⟨hp,hi⟩

theorem rimVector_principal {B : TangentFrame x}
    {i : RimIndex x} {l : ℝ} (hi : raisedForm u x (B i) = l • (B i : E n)) :
    raisedForm u x (rimVector B i) = l • rimVector B i := by
  rw [rimVector,map_smul,hi,smul_comm]

/-- If every tangential derivative vanishes, only the conormal component
of the gradient remains. -/
theorem only_conormal (hθ : Angle θ) (hx : ‖x‖ = radius θ)
    (B : TangentFrame x)
    (hf : ∀ i, fderiv ℝ f x (rimVector B i) = 0) :
    (scale x ^ 2)⁻¹ • gradient f x =
      fderiv ℝ f x (stereoOblique θ x) • stereoOblique θ x := by
  let v := (scale x ^ 2)⁻¹ • gradient f x -
    fderiv ℝ f x (stereoOblique θ x) • stereoOblique θ x
  have ht : roundMetric x v (stereoOblique θ x) = 0 := by
    unfold v roundMetric
    rw [map_sub,inner_sub_left,grad_pairing,map_smul,real_inner_smul_left,
      ← roundMetric,conormal_unit hθ hx,mul_one,sub_self]
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hv : ⟪x,v⟫ = 0 := by
    rw [metric_eq,stereoOblique,real_inner_smul_right,real_inner_comm x] at ht
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ (scale_pos x).ne'))).resolve_left
      (inv_ne_zero hs.ne')
  apply sub_eq_zero.mp
  apply orthogonal_to_frame B hv
  intro i
  rw [inner_sub_left,real_inner_smul_left,inner_gradient_left,hf i,real_inner_smul_left,
    stereoOblique,real_inner_smul_left,rimVector_tangent]
  simp

end CapillaryCM.Round
