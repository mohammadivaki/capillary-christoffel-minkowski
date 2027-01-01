import CapillaryCM.Round.Inverse

/-! # The inverse Gauss map in stereographic coordinates -/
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

def altitude (u : E n → ℝ) (x : E n) := scale x * height u x

def foot (u : E n → ℝ) (x : E n) := gradient u x + altitude u x • x

def contact (u : E n → ℝ) (x : E n) := ambient n (foot u x,altitude u x)

def formMap (u : E n → ℝ) (x : E n) :=
  fderiv ℝ (gradient u) x + altitude u x • ContinuousLinearMap.id ℝ (E n)

def formAt (u : E n → ℝ) (x a b : E n) := D2 u x a b + altitude u x * ⟪a,b⟫

theorem formMap_apply (u : E n → ℝ) (x a : E n) :
    formMap u x a = fderiv ℝ (gradient u) x a + altitude u x • a := rfl

theorem formMap_pair (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    ⟪formMap u x a,b⟫ = formAt u x a b := by
  rw [formMap_apply,inner_add_left,grad_pair hu,real_inner_smul_left,formAt]

theorem altitude_diff (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (altitude u) x :=
  ((scale_smooth n).differentiable (by simp) x).mul (height_diff hu)

theorem altitude_D (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    fderiv ℝ (altitude u) x a = -scale x * formAt u x a x := by
  unfold altitude
  rw [fderiv_fun_mul ((scale_smooth n).differentiable (by simp) x) (height_diff hu)]
  simp [scale_D,D_height hu,formAt,altitude,real_inner_comm x a]
  ring

theorem foot_diff (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (foot u) x :=
  (grad_diff hu).add ((altitude_diff hu).smul differentiableAt_id)

theorem contact_diff (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (contact u) x :=
  (ambient n).differentiableAt.comp x ((foot_diff hu).prodMk (altitude_diff hu))

theorem contact_D (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    fderiv ℝ (contact u) x a =
      fderiv ℝ stereo x ((scale x)⁻¹ • formMap u x a) := by
  have hh := (ambient n).hasFDerivAt.comp x
    (((grad_diff hu).hasFDerivAt.add ((altitude_diff hu).hasFDerivAt.smul (hasFDerivAt_id x))).prodMk
      (altitude_diff hu).hasFDerivAt)
  have he : fderiv ℝ scale x ((scale x)⁻¹ • formMap u x a) = fderiv ℝ (altitude u) x a := by
    rw [scale_D,real_inner_smul_right,real_inner_comm,formMap_pair hu,altitude_D hu]
    field_simp [(scale_pos x).ne']
  rw [stereo_D,he,smul_inv_smul₀ (scale_pos x).ne',show fderiv ℝ (contact u) x = _ from hh.fderiv]
  simp [formMap_apply,add_assoc,add_comm,add_left_comm]

theorem contact_orthogonal (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    ⟪fderiv ℝ (contact u) x a,stereo x⟫ = 0 := by
  rw [contact_D hu,stereo_orthogonal]

theorem contact_form (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    ⟪fderiv ℝ (contact u) x a,fderiv ℝ stereo x b⟫ = scale x * formAt u x a b := by
  rw [contact_D hu,← roundMetric,metric_eq,real_inner_smul_left,formMap_pair hu]
  field_simp [(scale_pos x).ne']

theorem stereo_pair (p : E n) (r : ℝ) (x : E n) :
    ⟪ambient n (p,r),stereo x⟫ = scale x * ⟪p,x⟫ + r * (scale x - 1) := by
  rw [stereo,ambient_inner,dot]
  simp only [real_inner_smul_right]

theorem stereo_gap (u : E n → ℝ) (x y : E n) :
    ⟪contact u x,stereo y⟫ =
      scale y * (u x + fderiv ℝ u x (y-x) - altitude u x * ‖y-x‖^2 / 2) := by
  rw [contact,stereo_pair,foot,inner_add_left,real_inner_smul_left,inner_gradient_left,
    map_sub,norm_sub_sq_real,real_inner_comm x y]
  have hx := scale_mul x
  have hy := scale_mul y
  unfold altitude height
  linear_combination
    scale y * (u x - fderiv ℝ u x x) / 2 * hx +
    scale x * (u x - fderiv ℝ u x x) / 2 * hy

theorem contact_value (u : E n → ℝ) (x : E n) :
    ⟪contact u x,stereo x⟫ = rescale u x := by
  simp [stereo_gap,rescale]

theorem contact_pairing (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    fderiv ℝ (rescale u) x a = ⟪contact u x,fderiv ℝ stereo x a⟫ := by
  have he : patchSupport (contact u) = rescale u := funext (contact_value u)
  rw [← he,patchSupport_D (contact_diff hu) (contact_orthogonal hu)]

theorem Represents.contact_eq (he : Represents θ σ u) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hx : x ∈ disk n (radius θ)) :
    contact u x = sphericalGradient θ σ (modelPoint θ x) +
      σ (modelPoint θ x) • translate θ (modelPoint θ x) := by
  rw [grad_modelPoint hθ hx (cd2_diff (rescale_regular (hu x hx))) he,translate_model,
    show σ (modelPoint θ x) = rescale u x from (he hx).symm]
  exact decompose x _ (contact_value u x).symm (contact_pairing (hu x hx))

theorem Represents.contact_inverse (he : Represents θ (capSupport θ Γ ν) u)
    (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hu : C2 (radius θ) u) (hx : x ∈ disk n (radius θ)) :
    contact u x = inverseNormal θ Γ ν (modelPoint θ x) := by
  rw [he.contact_eq hθ hu hx,lemma_2_2_position hθ h ((model_bijective n hθ).mapsTo hx)]

end CapillaryCM.Round
