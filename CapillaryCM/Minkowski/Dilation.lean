import CapillaryCM.Rank.Matrix
import CapillaryLp.Rotation

/-! # The stereographic equation on a fixed disk
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Minkowski

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide CapillaryCM.Round
open scoped Matrix.Norms.Elementwise NNReal

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

variable {U V : ℕ → E n → ℝ} {M D : ℝ≥0}

open Matrix

def dilation (n : ℕ) (r : ℝ) : E n →L[ℝ] E n :=
  r • ContinuousLinearMap.id ℝ (E n)

def dilate (r : ℝ) (u : E n → ℝ) := u ∘ dilation n r

def coefficient (r : ℝ) (x : E n) := (scale (r • x))⁻¹ / r^2

def shape (r : ℝ) (u : E n → ℝ) (x : E n) :=
  coefficient r x • Hess u x + height u x • (1 : Mat n)

theorem dilate_reg {m : WithTop ℕ∞} (hu : ContDiffAt ℝ m u (r • x)) :
    ContDiffAt ℝ m (dilate r u) x :=
  hu.comp x (dilation n r).contDiff.contDiffAt

theorem dilate_deriv (hu : DifferentiableAt ℝ u (r • x)) (a : E n) :
    fderiv ℝ (dilate r u) x a = fderiv ℝ u (r • x) (r • a) := by
  change DifferentiableAt ℝ u ((dilation n r) x) at hu
  rw [dilate,fderiv_comp _ hu (dilation n r).differentiableAt,(dilation n r).hasFDerivAt.fderiv]
  rfl

theorem dilate_height (hu : DifferentiableAt ℝ u (r • x)) :
    height (dilate r u) x = height u (r • x) := by
  rw [height,dilate_deriv hu]
  rfl

theorem dilate_hess (hu : ContDiffAt ℝ 2 u (r • x)) :
    Hess (dilate r u) x = r^2 • Hess u (r • x) := by
  refine form_ext (fun a b => ?_)
  rw [form_smul,form_Hess (dilate_reg hu),form_Hess hu,dilate,DiskSpace.D2_linear (dilation n r) hu]
  change D2 u (r • x) (r • a) (r • b) = _
  rw [map_smul,map_smul]
  change r * (r * D2 u (r • x) a b) = _
  rw [sq,mul_assoc]

theorem shape_dilate (hr : 0 < r) (hu : ContDiffAt ℝ 2 u (r • x)) :
    shape r (dilate r u) x = tensorMat u (r • x) := by
  rw [shape,dilate_hess hu,dilate_height (cd2_diff hu),coefficient,smul_smul,
    div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'),tensorMat]

theorem coefficient_pos (hr : 0 < r) (x : E n) : 0 < coefficient r x :=
  div_pos (inv_pos.mpr (scale_pos _)) (sq_pos_of_pos hr)

theorem coefficient_reg (r : ℝ) : ContDiff ℝ ∞ (coefficient (n:=n) r) :=
  (((scale_smooth n).comp (dilation n r).contDiff).inv (fun _ => (scale_pos _).ne')).div_const _

theorem coefficient_formula (hr : 0 < r) (x : E n) :
    coefficient r x = (1/r^2 + ‖x‖^2)/2 := by
  rw [coefficient,scale,norm_smul,Real.norm_of_nonneg hr.le,inv_div]
  field_simp

end CapillaryCM.Minkowski
