import CapillaryCM.Center.Boundary

/-! # Existence of an interior minimizing point -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


def Centered (R : ℝ) (a J : E n → ℝ) (j : ℝ → ℝ) (h : E n → ℝ) (y : E n) :=
  Inside R h y ∧ ∀ b, moment R a J j h y b = 0

theorem min_centered (hR : 0 < R) (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hh : Support R h) (hy : y ∈ base R h)
    (hm : IsMinOn (improper R a J j h) (base R h) y) : Centered R a J j h y := by
  have hi := min_inside hR ha hJ hj hh hy hm
  refine ⟨hi,fun b => ?_⟩
  have hmin : IsLocalMin (fun t : ℝ => energy R a J j h (y - t • b)) 0 := by
    have ht := (line_tendsto y b).eventually ((inside_open hh.cont).mem_nhds hi)
    filter_upwards [ht] with t ht'
    have hz : Inside R h (y - t • b) := ht'
    have he : improper R a J j h y ≤ improper R a J j h (y - t • b) := hm hz.mem
    rw [improper_eq ha hJ hj hh.cont hi,improper_eq ha hJ hj hh.cont hz,
      EReal.coe_le_coe_iff] at he
    simpa only [zero_smul,sub_zero] using he
  exact hmin.hasDerivAt_eq_zero (first_variation ha hJ hj hh.cont hi b)

theorem minimum (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hh : Support R h) :
    ∃ y ∈ base R h, IsMinOn (improper R a J j h) (base R h) y := by
  obtain ⟨z,hz⟩ := hh.interior
  exact LowerSemicontinuousOn.exists_isMinOn ⟨z,hz.mem⟩
    (base_compact hR hh.cont.continuousOn) ((lower_improper R ha hJ hj hh.cont).lowerSemicontinuousOn _)

theorem exists_center (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hh : Support R h) :
    ∃ y, Centered R a J j h y := by
  obtain ⟨y,hy,hm⟩ := minimum hR ha hJ hj hh
  exact ⟨y,min_centered hR ha hJ hj hh hy hm⟩

end CapillaryCM.Center
