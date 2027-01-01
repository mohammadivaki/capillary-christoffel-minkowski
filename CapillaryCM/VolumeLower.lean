import CapillaryCM.SupportUpper
import CapillaryLp.SweepVolume

/-! # The mixed-volume lower bound for k = n -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {P X V δ : ℝ}

theorem first_volume_lower (hn : 0 < n) (hP : 0 < P) (hX : 0 < X)
    (hδ : 0 < δ) (hf : δ * X ≤ V) (haf : P^n * V ≤ X^(n+1)) :
    δ * (min δ 1 * P) ≤ V := by
  have hh : P^n * δ ≤ X^n := by
    rw [pow_succ] at haf
    apply (mul_le_mul_iff_left₀ hX).mp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hf (pow_nonneg hP.le _)).trans haf
  have hm : 0 < min δ 1 := lt_min hδ zero_lt_one
  have ht : (min δ 1) ^ n ≤ δ := by
    have he := pow_le_pow_of_le_one hm.le (min_le_right _ _) hn
    rw [pow_one] at he
    exact he.trans (min_le_left _ _)
  have hl : (min δ 1 * P)^n ≤ X^n := by
    rw [mul_pow,mul_comm]
    exact (mul_le_mul_of_nonneg_left ht (pow_nonneg hP.le _)).trans hh
  exact (mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ hn.ne' hX.le hl) hδ.le).trans hf

theorem volume_pairing (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hp : Positive R u) :
    volume.real (solid R u : Set (E (n+1))) = pairing R n u u / (n+1:ℝ) := by
  rw [solid_vol hn hR hu,volume_body hn hR hu hp,pairing]
  simp only [area,mixedHess,md_top]

theorem pairing_lower (hu : Cap R u) (hp : Positive R u)
    (h : ∀ x ∈ disk n R, δ ≤ sigma n u x) :
    δ * pairing R n u (model R) ≤ pairing R n u u := by
  have hc := (hu.reg.cont.mul (area_cont (model_cap n R).reg n)).integrableOn_compact
    (μ:=volume) (disk_compact _ _)
  have hd := (hu.reg.cont.mul (area_cont hu.reg n)).integrableOn_compact
    (μ:=volume) (disk_compact _ _)
  rw [pairing,pairing,← integral_const_mul]
  refine setIntegral_mono_on (hc.const_mul δ) hd (disk_compact _ _).measurableSet fun x hx => ?_
  have he := h x hx
  rw [sigma,Nat.choose_self,Nat.cast_one,one_mul,le_div_iff₀ (Hess_w_pos x).det_pos] at he
  change δ * (u x * area n (model R) x) ≤ u x * area n u x
  rw [show area n (model R) x = (Hess w x).det by
    rw [area,mixedHess,Hess_model,md_top],mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (hp _ hx).le

theorem volume_lower (hn : 0 < n) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∀ u : E n → ℝ, Cap R u → Positive R u →
      (∀ x ∈ disk n R, δ ≤ sigma n u x) →
      c ≤ volume.real (solid R u : Set (E (n+1))) := by
  have hm := model_cap n R
  have hp := model_positive n hR
  have hc := pairing_pos hn hR hm hm hp hp le_rfl
  refine ⟨δ * (min δ 1 * pairing R n (model (n:=n) R) (model R)) / (n+1:ℝ),
    by positivity,fun u hu hf he => ?_⟩
  rw [volume_pairing hn hR hu hf]
  have hl := pairing_pos hn hR hm hu hp hf le_rfl
  exact div_le_div_of_nonneg_right
    (first_volume_lower hn hc hl hδ (pairing_lower hu hf he) (pairing_af hn hR hm hu hp hf le_rfl))
    (by positivity)

end CapillaryCM
