import CapillaryCM.Minkowski.Exclusion

/-! # The spherical Hessian of the height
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

open Matrix CapillaryLp.TraceEstimate

variable {H P Q : Mat n} {F : E n → ℝ}


theorem height_reg (hu : ContDiffAt ℝ 3 u x) : ContDiffAt ℝ 2 (height u) x :=
  (cd3_to2 hu).sub ((hu.fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_id)

theorem height_second (hu : ContDiffAt ℝ 3 u x) (a b : E n) :
    D2 (height u) x a b = -D3 u x x a b - D2 u x a b := by
  let L : (E n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ b
  have he : (fun y => L (fderiv ℝ (height u) y)) =ᶠ[𝓝 x]
      fun y => -(D2 u y b y) :=
    (hu.eventually (by simp)).mono fun _ hy => D_height (cd3_to2 hy) b
  have hh := D_linear L (cd2_diffD (height_reg hu)) a
  have hi := (cd3_D2 hu).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (fun y => D2 u y b) x := hi.clm_apply (differentiableAt_const b)
  have hi' : DifferentiableAt ℝ (fun y : E n => y) x := differentiableAt_id
  rw [he.fderiv_eq,fderiv_fun_neg,fderiv_clm_apply hd hi',
    fderiv_clm_apply hi (differentiableAt_const b)] at hh
  have hs : D2 u x b a = D2 u x a b := ((cd3_to2 hu).isSymmSndFDerivAt (by simp)).eq _ _
  rw [D3_left hu x a,D3_right hu a x b,← hs]
  simp [L,D3,D2,sub_eq_add_neg,add_comm] at hh ⊢
  exact hh.symm

theorem height_cov (hu : ContDiffAt ℝ 3 u x) (a b : E n) :
    covHess (height u) x a b = -form (Hess u x) a b - form (fderiv ℝ (Hess u) x x) a b -
      (1 / w x^2) * form (symOuter (act (Hess u x) x) x) a b := by
  have hp := cd3_to2 hu
  rw [covHess,connection,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    D_height hp,D_height hp,D_w,D_w,height_second hu,form_D_Hess hu,
    symOuter,form_add,outer_form,outer_form,inner_act,inner_act,
    form_Hess hp,form_Hess hp,form_Hess hp]
  have hs (c : E n) : D2 u x x c = D2 u x c x := (hp.isSymmSndFDerivAt (by simp)).eq _ _
  rw [hs a,hs b]
  ring

theorem height_matrix (hu : ContDiffAt ℝ 3 u x) :
    covMatrix (height u) x = -Hess u x - fderiv ℝ (Hess u) x x -
      (1 / w x^2) • symOuter (act (Hess u x) x) x := by
  ext i j
  rw [covMatrix,of_apply,height_cov hu]
  have he (H : Mat n) (hh : H.IsHermitian) : form H (e i) (e j) = H i j := by
    rw [symm_form hh]
    simp [form,e,Matrix.mulVec,dotProduct]
  rw [he _ (isHermitian_hessianMatrix (cd3_to2 hu)),he _ (D_Hess_symm hu _),
    he _ (symOuter_symm _ _)]
  rfl

end CapillaryCM.Minkowski
