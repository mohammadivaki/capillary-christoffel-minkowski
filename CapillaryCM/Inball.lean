import CapillaryCM.BaseRadii

/-! # A ball of radius equal to the inradius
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

theorem maximal_inball (hn : 0 < n) (hc : IsCompact Ω) (hne : Ω.Nonempty)
    (hi : 0 < innerRadius Ω) : ∃ z, closedBall z (innerRadius Ω) ⊆ Ω := by
  have hn' : Ωᶜ.Nonempty := by
    refine Set.nonempty_compl.mpr fun h => ?_
    have hl := innerRadius_le_diam (z:=(0 : E n)) hn hc
      (show 0 ≤ diam Ω + 1 by linarith [diam_nonneg (s:=Ω)]) (by rw [h]; exact subset_univ _)
    linarith
  obtain ⟨z,_,hz⟩ := hc.exists_isMaxOn hne (continuous_infDist_pt (s:=Ωᶜ)).continuousOn
  have hmax : innerRadius Ω ≤ infDist z Ωᶜ := by
    obtain ⟨u,hu⟩ := hne
    refine csSup_le ⟨0,le_rfl,u,by simpa using hu⟩ ?_
    rintro r ⟨hr,x,hx⟩
    refine le_trans ?_ (hz (hx (mem_closedBall_self hr)))
    apply (le_infDist hn').mpr
    intro y hy
    exact le_of_not_gt fun h => hy (hx (mem_closedBall.mpr ((dist_comm y x).trans_le h.le)))
  refine ⟨z,?_⟩
  rw [← closure_ball z hi.ne']
  exact closure_minimal ((ball_subset_ball hmax).trans ball_infDist_compl_subset) hc.isClosed

end CapillaryCM
