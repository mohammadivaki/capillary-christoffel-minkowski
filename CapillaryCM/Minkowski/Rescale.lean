import CapillaryCM.Green.Balance
import CapillaryCM.FirstCases

/-! # The moment conditions on the unit ball

We use the factor λⁿ⁺¹ to keep the moment conditions independent of the angle.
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

theorem scale_mem (hr : 0 < r) : r • x ∈ disk n r ↔ x ∈ disk n 1 := by
  rw [mem_disk,mem_disk,norm_smul,Real.norm_of_nonneg hr.le]
  exact ⟨fun h => (mul_le_mul_iff_right₀ hr).mp (by rwa [mul_one]),
    fun h => (mul_le_mul_of_nonneg_left h hr.le).trans_eq (mul_one _)⟩

theorem shrink_mem (hr : 0 < r) (hx : x ∈ disk n r) : r⁻¹ • x ∈ disk n 1 := by
  rwa [← scale_mem hr,smul_inv_smul₀ hr.ne']

theorem disk_scale (hr : 0 < r) (f : E n → ℝ) :
    (∫ x in disk n r, f x) = r^n * ∫ x in disk n 1, f (r • x) := by
  rw [← integral_indicator (disk_compact _ _).measurableSet,
    ← integral_indicator (disk_compact _ _).measurableSet]
  have he : (disk n 1).indicator (fun x => f (r • x)) =
      fun x => (disk n r).indicator f (r • x) := by
    funext x
    by_cases hx : x ∈ disk n 1
    · rw [indicator_of_mem hx,indicator_of_mem ((scale_mem hr).mpr hx)]
    rw [indicator_of_notMem hx,indicator_of_notMem (mt (scale_mem hr).mp hx)]
  rw [he,Measure.integral_comp_smul_of_nonneg _ _ _ (hR:=hr.le),smul_eq_mul,
    show Module.finrank ℝ (E n) = n by simp [E],mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')]

def data (θ : ℝ) (Φ : E (n+1) → ℝ) (x : E n) :=
  Φ (modelPoint θ (radius θ • x))

def density (θ : ℝ) (Φ : E (n+1) → ℝ) (x : E n) :=
  scale (radius θ • x) ^ (n+1) * data θ Φ x

def ZeroMoment (g : E n → ℝ) : Prop :=
  ∀ i : Fin n, (∫ x in disk n 1, ⟪e i,x⟫ * g x) = 0

theorem zero_iff (hθ : Angle θ) :
    BalancedOnCap θ Φ ↔ ZeroMoment (density θ Φ) := by
  have hr := radius_pos hθ
  refine forall_congr' fun i => ?_
  rw [cap_integral hθ,disk_scale hr,mul_eq_zero,or_iff_right (pow_ne_zero _ hr.ne')]
  have he (x : E n) :
      scale (radius θ • x) ^ n * (⟪modelPoint θ (radius θ • x),horizontal (e i)⟫ *
        Φ (modelPoint θ (radius θ • x))) = radius θ * (⟪e i,x⟫ * density θ Φ x) := by
    rw [horizontal_inner,real_inner_smul_right,density,data,pow_succ]
    ring
  simp_rw [he]
  rw [integral_const_mul,mul_eq_zero,or_iff_right hr.ne']

theorem data_reg (hθ : Angle θ) (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) :
    ContDiffOn ℝ 2 (data θ Φ) (disk n 1) := by
  have hr := radius_pos hθ
  have hc : ContDiff ℝ 2 (fun z : E n => radius θ • z) := by fun_prop
  have hm := ((Wide.model_smooth n θ).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp hc
  change ContDiffOn ℝ 2 (Φ ∘ (modelPoint θ ∘ (fun z : E n => radius θ • z))) _
  exact hΦ.comp hm.contDiffOn
    (fun _ hx => (model_bijective n hθ).mapsTo ((scale_mem hr).mpr hx))

theorem density_reg (hθ : Angle θ) (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) :
    ContDiffOn ℝ 2 (density θ Φ) (disk n 1) := by
  have hc : ContDiff ℝ 2 (fun z : E n => radius θ • z) := by fun_prop
  have hs := ((scale_smooth n).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).comp hc
  exact (hs.pow (n+1)).contDiffOn.mul (data_reg hθ hΦ)

theorem density_positive (hθ : Angle θ) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q) :
    Positive 1 (density θ Φ) :=
  fun _ hx => mul_pos (pow_pos (scale_pos _) _)
    (hp _ ((model_bijective n hθ).mapsTo ((scale_mem (radius_pos hθ)).mpr hx)))

end CapillaryCM.Minkowski
