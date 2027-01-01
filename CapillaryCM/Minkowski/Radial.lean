import CapillaryCM.Minkowski.Support

/-! # Radial derivatives of the elementary symmetric functions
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


theorem radius_product (hn : 1 ≤ n) (hh : H.PosDef) (hp : P.PosDef) :
    md n H P * P.det ≤ md 1 H P * slot n H P P := by
  have ha := md_maclaurin hh hp hn le_rfl hn
  have hb := slot_power hn le_rfl hh hp hp
  have hc := md_pos hh hp 1
  have hd : 0 < slot n H P P := by rw [slot_right hn le_rfl]; exact md_pos hh hp _
  apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (by positivity)
  rw [md_self] at hb
  rw [pow_one] at ha
  have hh' := md_pos hh hp n
  have hp' := hp.det_pos
  calc
    _ = (P.det^(n-1) * md n H P) * (md n H P ^ (n-1) * P.det) := by
      have he (z : ℝ) : z^n = z^(n-1) * z := by rw [← pow_succ,Nat.sub_add_cancel hn]
      rw [mul_pow,he (md n H P),he P.det]
      ring
    _ ≤ _ := (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (mul_pow _ _ _).symm

theorem radius_inequality (hn : 1 ≤ n) (hh : H.PosDef) (hp : P.PosDef) (r : ℝ) :
    2 * r * md n H P ≤ md 1 H P / P.det * md n H P + r^2 * slot n H P P := by
  have hm := md_pos hh hp n
  have hd : 0 < slot n H P P := by rw [slot_right hn le_rfl]; exact md_pos hh hp _
  have h : md n H P ≤ md 1 H P / P.det * slot n H P P := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp.det_pos]
    exact radius_product hn hh hp
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [sq_nonneg (md n H P - r * slot n H P P),mul_le_mul_of_nonneg_right h hm.le]

theorem sigma_deriv (hu : ContDiffAt ℝ 3 u x) (k : ℕ) :
    DifferentiableAt ℝ (sigma k u) x ∧
    fderiv ℝ (sigma k u) x x * (Hess w x).det =
      (n.choose k:ℝ) * (fderiv ℝ (area k u) x x +
        (n+2) * (‖x‖^2 / w x^2) * area k u x) := by
  have he : sigma k u = fun z => (n.choose k:ℝ) * (w z ^ (n+2) * area k u z) := by
    funext z
    rw [sigma,det_Hess_w,div_inv_eq_mul]
    ring
  have hd := (cd3_area hu k).differentiableAt one_ne_zero
  have hf : DifferentiableAt ℝ (sigma k u) x := by
    rw [he]
    exact (((w_diff x).pow _).mul hd).const_mul _
  refine ⟨hf,?_⟩
  have hw := fderiv_line (w_diff x) x
  rw [D_w,real_inner_self_eq_norm_sq] at hw
  have h := (fderiv_line hf x).unique (by
    rw [he]
    exact (((hw.pow (n+2)).mul (fderiv_line hd x)).const_mul (n.choose k:ℝ)))
  simp only [Pi.pow_apply,zero_smul,add_zero,show n+2-1 = n+1 by omega,Nat.cast_add,Nat.cast_ofNat] at h
  have hp := w_pos x
  rw [h,det_Hess_w]
  field_simp
  ring

end CapillaryCM.Minkowski
