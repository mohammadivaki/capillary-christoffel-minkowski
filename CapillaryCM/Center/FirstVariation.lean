import CapillaryCM.Center.Differentiation

/-! # The first variation in Lemma 4.3
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


theorem line_tendsto (y b : E n) :
    Tendsto (fun t : ℝ => y - t • b) (𝓝 0) (𝓝 y) := by
  have hh : Continuous (fun t : ℝ => y - t • b) := by fun_prop
  simpa using (hh.tendsto 0)

theorem Increasing.primitive_D (hj : Increasing j) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (primitive j) (j s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((hj.cont.mono (show Set.uIcc (1:ℝ) s ⊆ Ioi 0 from
      fun _ ht => (lt_min one_pos hs).trans_le ht.1)).intervalIntegrable)
    (hj.cont.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hj.cont.continuousAt (isOpen_Ioi.mem_nhds hs))

theorem negative_moment (ha : Weight a) (hJ : Weight J) (hj : ContinuousOn j (Ioi 0))
    (hc : Continuous h) (hy : Inside R h y) (b : E n) :
    weighted R a (factor a J) j h y b = -moment R a J j h y b := by
  rw [weighted_apply ha hJ.cont hj hc hy,moment,← integral_neg]
  refine setIntegral_congr_fun (disk_compact _ _).measurableSet fun x _ => ?_
  rw [density,valueD_apply]
  simp only [smul_eq_mul]
  ring

theorem first_variation (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) (hy : Inside R h y) (b : E n) :
    HasDerivAt (fun t : ℝ => energy R a J j h (y - t • b)) (moment R a J j h y b) 0 := by
  have hl : HasDerivAt (fun t : ℝ => y - t • b) (-b) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_sub y
  have h₀ : Inside R h (y - (0:ℝ) • b) := by simpa
  have hh := (weighted_deriv ha hJ.cont hj.cont hj.primitive_D hc h₀).comp_hasDerivAt 0 hl
  rw [zero_smul,sub_zero,map_neg,negative_moment ha hJ hj.cont hc hy,neg_neg] at hh
  exact hh

end CapillaryCM.Center
