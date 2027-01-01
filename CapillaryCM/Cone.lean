import CapillaryCM.ConeSection

/-! # The volume of the oblique cone in Theorem 5.2
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {Ω : Set (E n)} {G : E n → E n} {M r : ℝ} {p q z : E n}


variable {K : Set (Space n)} {H t : ℝ}

theorem ballVol_mul (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ballVol n (a*r) = a^n * ballVol n r := by
  unfold ballVol disk
  rw [measureReal_def,measureReal_def,Measure.addHaar_closedBall volume _ (mul_nonneg ha hr),
    Measure.addHaar_closedBall volume _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),mul_pow,mul_assoc]

theorem cone_integral (n : ℕ) (hH : 0 < H) :
    (∫ t in Icc (0:ℝ) H, (1-t/H)^n) = H/(n+1:ℝ) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hH.le]
  have he (t : ℝ) : (1-t/H)^n = (H⁻¹)^n * (H-t)^n := by
    rw [← mul_pow,inv_mul_eq_div,sub_div,div_self hH.ne']
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) H,sub_self,sub_zero,
    integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,pow_succ,inv_pow]
  field_simp

theorem volume_right (z : E n) (hr : 0 < r) (hH : 0 < H) :
    volume.real (coneHull z r z H) = ballVol n r * (H/(n+1:ℝ)) := by
  let S := coneHull z r z H
  have hc : IsCompact S := coneHull_compact _ _ _ _
  have hi : Integrable (S.indicator (1 : Space n → ℝ)) volume := by
    rw [integrable_indicator_iff hc.measurableSet]
    exact continuousOn_const.integrableOn_compact hc
  rw [Measure.volume_eq_prod] at hi
  rw [← integral_indicator_one hc.measurableSet,Measure.volume_eq_prod,
    integral_prod_symm _ hi,← cone_integral n hH,← integral_const_mul,← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Icc 0 H
  · rw [indicator_of_mem ht]
    have he : (fun x => S.indicator (1 : Space n → ℝ) (x,t)) =
        (closedBall z ((1-t/H)*r)).indicator (1 : E n → ℝ) := by
      rw [← cone_section z hr hH ht]
      funext x
      rfl
    change (∫ x, S.indicator (1 : Space n → ℝ) (x,t)) = _
    rw [he,integral_indicator_one measurableSet_closedBall,ballVol_center,
      ballVol_mul n (sub_nonneg.mpr ((div_le_one hH).mpr ht.2)) hr.le,mul_comm]
  rw [indicator_of_notMem ht]
  have hz (x : E n) : (x,t) ∉ S := fun h => ht (cone_level hr hH h)
  simp [hz]

theorem cone_volume (hk : IsCompact K) (hc : Convex ℝ K) (hp : (p,H) ∈ K)
    (hz : ∀ y ∈ closedBall z r, (y,0) ∈ K) (hr : 0 < r) (hH : 0 < H) :
    ballVol n r * (H/(n+1:ℝ)) ≤ volume.real K := by
  have he := measureReal_mono (μ:=volume) (coneHull_subset hc hp hz) hk.measure_lt_top.ne
  rw [← volume_right z hr hH,measureReal_def,← volume_oblique z p r hH]
  exact he

end CapillaryCM
