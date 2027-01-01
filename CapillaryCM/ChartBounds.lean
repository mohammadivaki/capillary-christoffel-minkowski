import CapillaryCM.Higher
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Passing the bounds in Proposition 4.10 between charts
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {m : ℕ} {B C r : ℝ} {M : ℝ≥0}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivatives through order m in a closed disk chart. -/
def ChartBound (R : ℝ) (m : ℕ) (C : ℝ) (f : E n → V) :=
  ∀ j ≤ m, ∀ x ∈ disk n R, ‖iteratedFDerivWithin ℝ j f (disk n R) x‖ ≤ C

theorem ChartBound.of_smooth {f : E n → V} (hR : 0 < R)
    (hf : ∀ x ∈ disk n R, ContDiffAt ℝ ∞ f x)
    (h : ∀ j ≤ m, ∀ x ∈ disk n R, ‖iteratedFDeriv ℝ j f x‖ ≤ C) :
    ChartBound R m C f := by
  intro j hj x hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (disk_unique n hR)
    ((hf _ hx).of_le (by simp)) hx]
  exact h _ hj _ hx

theorem fixed_chart_bound {f : E n → V} (hR : 0 < R) (m : ℕ)
    (hf : ∀ x ∈ disk n R, ContDiffAt ℝ ∞ f x) :
    ∃ B, 1 ≤ B ∧ ChartBound R m B f := by
  have hh (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) (disk n R) :=
    fun x hx => ((hf x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose D hd using fun j => (disk_compact n R).exists_bound_of_continuousOn (hh j)
  let K := (Finset.range (m+1)).sup (fun j => (D j).toNNReal)
  refine ⟨1 + (K:ℝ),le_add_of_nonneg_right (by positivity),ChartBound.of_smooth hR hf ?_⟩
  intro j hj x hx
  have he : (D j).toNNReal ≤ K := Finset.le_sup (f:=fun j => (D j).toNNReal)
    (Finset.mem_range.mpr (by omega))
  exact (hd j _ hx).trans ((Real.le_coe_toNNReal _).trans
    ((NNReal.coe_le_coe.mpr he).trans (le_add_of_nonneg_left zero_le_one)))

theorem ChartBound.congr (hu : ChartBound R m C u) (he : EqOn u v (disk n R)) :
    ChartBound R m C v := by
  intro j hj x hx
  rw [← iteratedFDerivWithin_congr he hx j]
  exact hu j hj x hx

theorem ChartBound.comp {g : E n → E n} (hR : 0 < R) (hr : 0 < r)
    (hu : ChartBound R m C u) (hg : ChartBound r m B g)
    (hs : Smooth R u) (hd : ∀ y ∈ disk n r, ContDiffAt ℝ ∞ g y)
    (hmap : MapsTo g (disk n r) (disk n R)) (hB : 1 ≤ B) (hC : 0 ≤ C) :
    ChartBound r m (m.factorial * C * B^m) (u ∘ g) := by
  have h₁ : ContDiffOn ℝ ∞ u (disk n R) := fun _ hx => (hs _ hx).contDiffWithinAt
  have h₂ : ContDiffOn ℝ ∞ g (disk n r) := fun _ hx => (hd _ hx).contDiffWithinAt
  intro j hj x hx
  have h₃ : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDerivWithin ℝ i g (disk n r) x‖ ≤ B^i :=
    fun i hi hij => (hg i (hij.trans hj) _ hx).trans (by simpa using pow_le_pow_right₀ hB hi)
  apply le_trans (norm_iteratedFDerivWithin_comp_le h₁ h₂ (n:=j) (by simp)
    (disk_unique _ hR) (disk_unique _ hr) hmap hx
    (fun i hi => hu _ (hi.trans hj) _ (hmap hx)) h₃)
  have hl : (j.factorial:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hj
  exact mul_le_mul (mul_le_mul_of_nonneg_right hl hC) (pow_le_pow_right₀ hB hj)
    (pow_nonneg (zero_le_one.trans hB) _) (by positivity)

theorem ChartBound.mul (hR : 0 < R) (hu : ChartBound R m C u) (hv : ChartBound R m B v)
    (hs : Smooth R u) (ht : Smooth R v) (hC : 0 ≤ C) :
    ChartBound R m ((2:ℝ)^m * C * B) (fun x => u x * v x) := by
  have h₁ : ContDiffOn ℝ ∞ u (disk n R) := fun _ hx => (hs _ hx).contDiffWithinAt
  have h₂ : ContDiffOn ℝ ∞ v (disk n R) := fun _ hx => (ht _ hx).contDiffWithinAt
  have hB : 0 ≤ B := (norm_nonneg _).trans (hv 0 (Nat.zero_le _) 0 (zero_mem_disk n hR.le))
  intro j hj x hx
  apply le_trans (norm_iteratedFDerivWithin_mul_le h₁ h₂ (disk_unique _ hR) hx (n:=j) (by simp))
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * C * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i (hij.trans hj) _ hx) (by positivity))
        (hv (j-i) (by omega) _ hx) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^j * C * B := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      norm_cast
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hC) hB

theorem ChartBound.jet (hR : 0 < R) (hu : ChartBound R m C u)
    (hc : C2 R u) (hm : 2 ≤ m) : DiskSpace.JetBound R C.toNNReal u := by
  have he (j : ℕ) (hj : j ≤ 2) (x) (hx : x ∈ disk n R) :
      ‖iteratedFDeriv ℝ j u x‖ ≤ (C.toNNReal:ℝ) := by
    have hh := hu j (hj.trans hm) _ hx
    have h : (j:WithTop ℕ∞) ≤ 2 := by exact_mod_cast hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (disk_unique n hR) ((hc _ hx).of_le h) hx] at hh
    exact hh.trans (Real.le_coe_toNNReal _)
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · simpa only [norm_iteratedFDeriv_zero] using he 0 (by decide) x hx
  · simpa only [norm_iteratedFDeriv_one] using he 1 (by decide) x hx
  · have hh := he 2 le_rfl x hx
    rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hh
    exact hh

end CapillaryCM
