import CapillaryCM.Holder.Classes

/-! # The change of density in the target space
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

open CapillaryLp.Wide (unitCap zeta_bijective)
open Round (AffineRep CapillaryFunction)
variable {θ : ℝ} {σ Φ : E (n+1) → ℝ} {C : Condition n}

variable {φ ψ : E n → ℝ}

def unweight (k : ℕ) (u : E n → ℝ) (x : E n) :=
  (n.choose k : ℝ) * u x / (Hess w x).det

theorem unweight_iff (hk : k ≤ n) :
    unweight k u x = φ x ↔ u x = weight k 0 φ x := by
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [unweight,weight,Real.rpow_zero,mul_one,eq_div_iff hc.ne',
    div_eq_iff (Hess_w_pos x).det_pos.ne',mul_comm (u x),mul_comm (Hess w x).det]

theorem regular_weight (hr : RangeCondition R α) (hk : k ≤ n) :
    Regular R α m (weight k 0 φ) ↔ Regular R α m φ := by
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hd : Smooth R (fun x : E n => (Hess w x).det / (n.choose k : ℝ)) := by
    intro x _
    simp only [det_Hess_w]
    exact ((w_smooth.contDiffAt.pow _).inv (pow_ne_zero _ (w_pos x).ne')).div_const _
  have hi : Smooth R (fun x : E n => (n.choose k : ℝ) / (Hess w x).det) := by
    intro x _
    simp only [det_Hess_w,div_inv_eq_mul]
    exact contDiffAt_const.mul (w_smooth.contDiffAt.pow _)
  constructor
  · intro h
    apply ((regular_smooth hr.high.le hi _).mul h hr.low).congr
    intro x _
    change (n.choose k : ℝ) / (Hess w x).det * weight k 0 φ x = φ x
    rw [div_mul_eq_mul_div]
    exact (unweight_iff hk).mpr rfl
  intro h
  apply ((regular_smooth hr.high.le hd _).mul h hr.low).congr
  intro x _
  simp [weight,div_mul_eq_mul_div]

theorem moment_weight_iff (hk : k ≤ n) :
    MomentCondition R φ ↔ Balanced R (weight k 0 φ) := by
  refine ⟨fun h => h.weight _,fun h => ?_⟩
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  apply (h.smul (n.choose k : ℝ)).congr
  intro x _
  simp [weight]
  field_simp [hc.ne']

theorem even_weight_iff (hk : k ≤ n) :
    EvenOn R φ ↔ EvenOn R (weight k 0 φ) := by
  refine ⟨fun h => weight_even h _ _,fun h x hx => ?_⟩
  rw [← show unweight k (weight k 0 φ) (-x) = φ (-x) from (unweight_iff hk).mpr rfl,
    ← show unweight k (weight k 0 φ) x = φ x from (unweight_iff hk).mpr rfl]
  simp [unweight,h _ hx,det_Hess_w]

theorem weight_congr (k : ℕ) (he : EqOn φ ψ (disk n R)) :
    EqOn (weight k 0 φ) (weight k 0 ψ) (disk n R) := by
  intro x hx
  rw [weight,weight,he hx]

end CapillaryCM.Holder
