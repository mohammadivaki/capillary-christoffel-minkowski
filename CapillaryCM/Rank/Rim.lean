import CapillaryCM.Green.Codazzi

/-! # The conormal derivative in Step 1 of Theorem 3.1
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

/-- Differentiate τ(eα,μ) = 0 along eβ. On the rim the tangent field is
the orthogonal projection of a fixed vector a to the tangent plane. -/
theorem rim_mixed_D (hR : 0 < R) (hu : C3 R u) (hr : Robin R u) (hx : ‖x‖ = R)
    (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) :
    form (fderiv ℝ (tensorMat u) x b) a x =
      ⟪b,a⟫ / R^2 * form (tensorMat u x) x x - form (tensorMat u x) a b := by
  let γ := rimCurve R x b
  let A := fun t => a - (⟪γ t,a⟫ / R^2) • γ t
  have h₀ : γ 0 = x := rim_zero hR x b
  have hA₀ : A 0 = a := by simp [A,h₀,ha]
  have hg : HasDerivAt γ b 0 := rim_deriv hR x b
  have hd : HasDerivAt A (-(⟪b,a⟫ / R^2) • x) 0 := by
    have hh := ((((hg.inner ℝ (hasDerivAt_const (0:ℝ) a)).div_const (R^2)).smul hg).const_sub a)
    simpa only [h₀,ha,inner_zero_right,zero_div,zero_smul,add_zero,zero_add,neg_smul] using! hh
  have hc := tensorMat_diff (hu _ (mem_disk.mpr hx.le))
  have hm : DifferentiableAt ℝ (tensorMat u) (γ 0) := by rwa [h₀]
  have he := (((action n).hasFDerivAt.comp_hasDerivAt 0
    (hm.hasFDerivAt.comp_hasDerivAt 0 hg)).clm_apply hd).inner ℝ hg
  have hz : (fun t => ⟪act (tensorMat u (γ t)) (A t),γ t⟫) = fun _ => 0 := by
    funext t
    have hy : ‖γ t‖ = R := rim_mem hR hx hb t
    have ht : ⟪γ t,A t⟫ = 0 := by
      rw [show A t = _ from rfl,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
        hy,div_mul_cancel₀ _ (by positivity),sub_self]
    rw [inner_act,rim_pair hu.c2 hr hy,robin_cross hR (hu.c2 _ (mem_disk.mpr hy.le)) hr hy ht,
      mul_zero]
  have hv := he.unique (show HasDerivAt (fun t => ⟪act (tensorMat u (γ t)) (A t),γ t⟫) 0 0
    from hz.symm ▸ hasDerivAt_const (0:ℝ) (0:ℝ))
  simp only [Function.comp_def,h₀,hA₀,map_smul,inner_add_left,real_inner_smul_left] at hv
  change form (tensorMat u x) a b + (form (fderiv ℝ (tensorMat u) x b) a x +
    -(⟪b,a⟫ / R^2) * form (tensorMat u x) x x) = 0 at hv
  linarith only [hv]

/-- The connection terms are the contributions of the Gauss and
Weingarten formulas for the boundary of the spherical cap. -/
theorem rim_connection (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) (H : Mat n) :
    form (commutator (frameSpin x b) H) a x =
      scale x * (R^2 * form H a b - ⟪b,a⟫ * form H x x) := by
  simp only [commutator,frameSpin,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    form_sub,form_smul,left_outer,right_outer,real_inner_self_eq_norm_sq,hx,ha,
    real_inner_comm x b,hb]
  ring

theorem conormal_codazzi (hR : 0 < R) (hu : C3 R u) (hr : Robin R u) (hx : ‖x‖ = R)
    (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) :
    form (fderiv ℝ (tensorMat u) x x) a b =
      (scale x - 1) * (⟪b,a⟫ / R^2 * form (tensorMat u x) x x - form (tensorMat u x) a b) := by
  have he := codazzi (hu _ (mem_disk.mpr hx.le)) x a b
  have hh : covariant u x x = fderiv ℝ (tensorMat u) x x := by
    simp [covariant,frameSpin,commutator]
  rw [hh,covariant,form_add,rim_mixed_D hR hu hr hx ha hb,rim_connection hx ha hb] at he
  rw [he]
  have hs := scale_mul x
  rw [hx] at hs
  field_simp
  linear_combination (R^2 * form (tensorMat u x) a b - ⟪b,a⟫ * form (tensorMat u x) x x) * hs

theorem tangential_identity (hR : 0 < R) (hu : C3 R u) (hr : Robin R u) (hx : ‖x‖ = R)
    (ha : ⟪x,a⟫ = 0) :
    form (fderiv ℝ (tensorMat u) x x) a a =
      (scale x - 1) * (‖a‖^2 / R^2 * form (tensorMat u x) x x - form (tensorMat u x) a a) := by
  simpa only [real_inner_self_eq_norm_sq] using conormal_codazzi hR hu hr hx ha ha

theorem eq_3_1 (hθ : Angle θ) (hu : C3 (radius θ) u) (hr : Robin (radius θ) u)
    (hx : ‖x‖ = radius θ) (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) :
    form (fderiv ℝ (tensorMat u) x (stereoOblique θ x)) a b =
      Real.cot θ * (⟪b,a⟫ / radius θ^2 * form (tensorMat u x) x x - form (tensorMat u x) a b) := by
  rw [stereoOblique,map_smul,form_smul,
    conormal_codazzi (radius_pos hθ) hu hr hx ha hb,scale_rim hθ hx,Real.cot_eq_cos_div_sin]
  ring

end CapillaryCM.Round
