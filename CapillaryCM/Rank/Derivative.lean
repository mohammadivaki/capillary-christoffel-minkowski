import CapillaryCM.Rank.Matrix

/-! # Derivatives of the matrix in a stereographic orthonormal frame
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

theorem inv_scale_D (x a : E n) : fderiv ℝ (fun y => (scale y)⁻¹) x a = ⟪x,a⟫ := by
  have hd := (hasDerivAt_inv (scale_pos x).ne').comp_hasFDerivAt x
    ((scale_smooth n).differentiable (by simp) x).hasFDerivAt
  rw [show fderiv ℝ (fun y => (scale y)⁻¹) x = _ from hd.fderiv]
  simp [scale_D]
  field_simp [(scale_pos x).ne']

theorem tensorMat_diff (hu : ContDiffAt ℝ 3 u x) : DifferentiableAt ℝ (tensorMat u) x :=
  ((((scale_smooth n).differentiable (by simp) x).inv (scale_pos x).ne').smul
    ((cd3_Hess hu).differentiableAt one_ne_zero)).add
      ((height_diff (cd3_to2 hu)).smul (differentiableAt_const _))

theorem tensorMat_D (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    fderiv ℝ (tensorMat u) x a =
      (scale x)⁻¹ • fderiv ℝ (Hess u) x a + ⟪x,a⟫ • Hess u x +
        (-D2 u x a x) • (1:Mat n) := by
  have hs := ((scale_smooth n).differentiable (by simp) x).inv (scale_pos x).ne'
  have hc := (cd3_Hess hu).differentiableAt one_ne_zero
  have hh := height_diff (cd3_to2 hu)
  have he := (hs.hasFDerivAt.smul hc.hasFDerivAt).add
    (hh.hasFDerivAt.smul (hasFDerivAt_const (1:Mat n) x))
  rw [show fderiv ℝ (tensorMat u) x = _ from he.fderiv]
  change (scale x)⁻¹ • fderiv ℝ (Hess u) x a +
      fderiv ℝ (fun z => (scale z)⁻¹) x a • Hess u x +
      (height u x • (0 : Mat n) + fderiv ℝ (height u) x a • (1:Mat n)) = _
  rw [inv_scale_D,D_height (cd3_to2 hu),smul_zero,zero_add]

theorem tensorMat_D_symm (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    (fderiv ℝ (tensorMat u) x a).IsHermitian := by
  rw [tensorMat_D hu]
  exact (((D_Hess_symm hu _).smul (by exact star_trivial _)).add
    ((isHermitian_hessianMatrix (cd3_to2 hu)).smul (by exact star_trivial _))).add
      (isHermitian_one.smul (by exact star_trivial _))

theorem tensorMat_D_form (hu : ContDiffAt ℝ 3 u x) (a b : E n) :
    form (fderiv ℝ (tensorMat u) x a) b b =
      (scale x)⁻¹ * D3 u x a b b + ⟪x,a⟫ * D2 u x b b - D2 u x a x * ‖b‖^2 := by
  rw [tensorMat_D hu,form_add,form_add,form_smul,form_smul,form_smul,form_one,
    real_inner_self_eq_norm_sq,form_D_Hess hu,form_Hess (cd3_to2 hu)]
  ring

theorem rim_pair (hu : C2 R u) (hr : Robin R u) (hx : ‖x‖ = R) (a b : E n) :
    form (tensorMat u x) a b = (scale x)⁻¹ * D2 u x a b := by
  rw [tensorMat,height_boundary hr hx,zero_smul,add_zero,form_smul,
    form_Hess (hu _ (mem_disk.mpr hx.le))]

end CapillaryCM.Round
