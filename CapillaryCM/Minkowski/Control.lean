import CapillaryCM.Minkowski.Trace

/-! # Control of the derivatives on the unit disk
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

variable {T : ℕ → ℝ} {β : ℝ} {i : ℕ}

open Matrix CapillaryLp.TraceEstimate

variable {H P Q : Mat n} {F : E n → ℝ}


open DiskSpace

theorem hess_bound (hn : 1 ≤ n) (hu : C2 1 u) (hx : x ∈ disk n 1)
    (hc : 1/2 ≤ coefficient r x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : 0 ≤ height u x) (hh' : height u x ≤ A)
    (hp : (shape r u x).PosSemidef) (ht : tr 1 (shape r u x) ≤ B) :
    ‖D2 u x‖ ≤ 2 * (A+B) := by
  have he (v : E n) : |D2 u x v v| ≤ 2 * (A+B) * ‖v‖^2 := by
    have h₁ := form_nn hp v
    have h₂ := (form_le_tr hn Matrix.PosDef.one hp v).trans
      (mul_le_mul_of_nonneg_right ht (form_nn Matrix.PosSemidef.one v))
    rw [shape_form (hu _ hx)] at h₁
    rw [shape_form (hu _ hx),form_one,real_inner_self_eq_norm_sq] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hh' (sq_nonneg ‖v‖)
    have h₄ := mul_nonneg hh (sq_nonneg ‖v‖)
    have h₅ := mul_le_mul_of_nonneg_right hc (abs_nonneg (D2 u x v v))
    rw [← abs_of_pos (show 0 < coefficient r x by linarith only [hc]),← abs_mul] at h₅
    have h₆ : |coefficient r x * D2 u x v v| ≤ (A+B)*‖v‖^2 := by
      rw [abs_le]
      constructor <;> linarith [mul_nonneg hA (sq_nonneg ‖v‖),mul_nonneg hB (sq_nonneg ‖v‖)]
    linarith only [h₅,h₆]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun a ha =>
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun b hb => ?_
  have hi := abs_le.mp (he (a+b))
  have hj := abs_le.mp (he (a-b))
  simp [hu.symm hx b a] at hi hj
  have hl := parallelogram_law_with_norm ℝ a b
  rw [ha,hb] at hl
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2,congrArg (fun t => 2 * (A+B) * t) hl]

theorem first_bound (hu : C2 1 u) (hx : x ∈ disk n 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : ∀ x ∈ disk n 1, ‖u x‖ ≤ A) (hh : ∀ x ∈ disk n 1, ‖D2 u x‖ ≤ B) :
    ‖fderiv ℝ u x‖ ≤ B * 2 + (A+A) := by
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun a ha => ?_
  let f (t : ℝ) := u (0+t • a)
  let g (t : ℝ) := fderiv ℝ u (0+t • a) a
  have hm (t : ℝ) (ht : t ∈ Icc 0 1) : 0+t • a ∈ disk n 1 := by
    rw [zero_add,mem_disk,norm_smul,ha,mul_one,Real.norm_of_nonneg ht.1]
    exact ht.2
  have hd (t) (ht : t ∈ Icc 0 1) : HasDerivAt f (g t) t := along_deriv (hu.diff (hm _ ht))
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hg : ‖g t‖ ≤ A+A := by
    rw [he,sub_zero,div_one]
    exact (norm_sub_le _ _).trans (add_le_add
      (hv _ (hm 1 (right_mem_Icc.mpr zero_le_one))) (hv _ (hm 0 (left_mem_Icc.mpr zero_le_one))))
  have hy := hm t (Ioo_subset_Icc_self ht)
  have hc := (disk_convex n 1).norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => hu.diffD hz) hh hy hx
  have hd' := hc.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (show ‖x‖ + ‖0+t • a‖ ≤ 2 by linarith [mem_disk.mp hx,mem_disk.mp hy])) hB)
  have hl := (fderiv ℝ u x - fderiv ℝ u (0+t • a)).le_of_opNorm_le hd' a
  rw [ha,mul_one] at hl
  exact (norm_le_norm_sub_add _ (g t)).trans (add_le_add hl hg)

end CapillaryCM.Minkowski
