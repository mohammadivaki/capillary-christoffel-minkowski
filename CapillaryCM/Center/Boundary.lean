import CapillaryCM.Center.HalfIntegral

/-! # The minimum cannot occur on the boundary of the base

The limit of the first variation is strictly negative. Thus the functional
decreases along the inward normal near the boundary point.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


theorem negative_near (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hh : Support R h) (hy : y ∈ base R h) (hne : ¬ Inside R h y) :
    ∃ b : E n, ∀ᶠ t : ℝ in 𝓝[>] 0,
      Inside R h (y - t • b) ∧ moment R a J j h (y - t • b) b < 0 := by
  obtain ⟨b,l,hl,hi,ht⟩ := derivative_limit hR ha hJ hj hh hy hne
  refine ⟨b,?_⟩
  filter_upwards [hi,ht.eventually (gt_mem_nhds hl)] with t hx ht'
  exact ⟨hx,by exact_mod_cast (show (moment R a J j h (y - t • b) b : EReal) < 0 from ht')⟩

theorem derivative_line (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hc : Continuous h) {t : ℝ} (hi : Inside R h (y - t • b)) :
    HasDerivAt (fun r : ℝ => energy R a J j h (y - r • b))
      (moment R a J j h (y - t • b) b) t := by
  have he := first_variation ha hJ hj hc hi b
  rw [hasDerivAt_iff_tendsto_slope_zero] at he ⊢
  simpa only [zero_add,zero_smul,sub_zero,add_smul,← sub_sub] using he

theorem min_inside (hR : 0 < R) (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hh : Support R h) (hy : y ∈ base R h)
    (hm : IsMinOn (improper R a J j h) (base R h) y) : Inside R h y := by
  by_contra hn
  obtain ⟨b,hs⟩ := negative_near hR ha hJ hj hh hy hn
  have hl := boundary_limit ha hJ hj hh.cont (hs.mono fun _ h => h.1)
  obtain ⟨r,hr,hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  have hd (t) (ht : t ∈ Ioo (0:ℝ) r) := derivative_line ha hJ hj hh.cont (hε ht).1
  have hanti : StrictAntiOn (fun t : ℝ => energy R a J j h (y - t • b)) (Ioo 0 r) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(hd t ht').deriv]
    exact (hε ht').2
  obtain ⟨t,ht,ht'⟩ := exists_between (show 0 < r from hr)
  obtain ⟨s,hp,hp'⟩ := exists_between ht
  have h₁ : s ∈ Ioo (0:ℝ) r := ⟨hp,hp'.trans ht'⟩
  have h₂ : t ∈ Ioo (0:ℝ) r := ⟨ht,ht'⟩
  have hu : (energy R a J j h (y - s • b) : EReal) ≤ improper R a J j h y := by
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with u h₀ hu
    have hu' : u ∈ Ioo (0:ℝ) r := ⟨h₀,lt_trans hu h₁.2⟩
    rw [improper_eq ha hJ hj hh.cont (hε hu').1]
    exact EReal.coe_le_coe (hanti hu' h₁ hu).le
  have hmin : improper R a J j h y ≤ improper R a J j h (y - t • b) := hm (hε h₂).1.mem
  rw [improper_eq ha hJ hj hh.cont (hε h₂).1] at hmin
  exact (hanti h₁ h₂ hp').not_ge (EReal.coe_le_coe_iff.mp (hu.trans hmin))

end CapillaryCM.Center
