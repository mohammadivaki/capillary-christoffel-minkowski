import CapillaryCM.Center.Monotone

/-! # Moving the origin in the direction of the inward normal
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


open scoped ENNReal

theorem Inside.pos (hy : Inside R h y) (ha : Weight a) (hx : x ∈ disk n R) :
    0 < value a h y x := mul_pos (ha.pos x) (hy x hx)

theorem Inside.cont_density (hy : Inside R h y) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hc : Continuous h) (b : E n) :
    ContinuousOn (density a J j h y b) (disk n R) :=
  ((hj.cont.comp (cont_value_at ha hc y).continuousOn
    (fun _ hx => hy.pos ha hx)).mul (continuous_const.inner continuous_id).continuousOn).mul
      (ha.cont.mul hJ.cont).continuousOn

theorem approach (ha : Weight a) (hc : Continuous h) (hy : y ∈ base R h)
    (hδ : 0 < δ) (hs : Safe R δ a h b y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Inside R h (y - t • b) ∧ Safe R δ a h b (y - t • b) := by
  have ht := (line_tendsto y b).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (hs.near ha hc)] with t hp hl
  refine ⟨fun x hx => ?_,hl⟩
  rcases le_or_gt ⟪b,x⟫ 0 with hs₀|hs₀
  · exact pos_of_mul_pos_right (hδ.trans (hl x hx hs₀)) (ha.pos x).le
  rw [gap,inner_sub_left,real_inner_smul_left]
  exact sub_pos.mpr ((sub_lt_self _ (mul_pos hp hs₀)).trans_le (hy x hx))

theorem density_mono (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    {s t : ℝ} (hst : s ≤ t) (hs : Inside R h (y - s • b)) (ht : Inside R h (y - t • b))
    (hx : x ∈ disk n R) :
    density a J j h (y - s • b) b x ≤ density a J j h (y - t • b) b x := by
  have he (r : ℝ) : value a h (y - r • b) x = value a h y x + r * (a x * ⟪b,x⟫) := by
    unfold value gap
    rw [inner_sub_left,real_inner_smul_left]
    ring
  unfold density
  apply mul_le_mul_of_nonneg_right _ (mul_pos (ha.pos x) (hJ.pos x)).le
  rcases le_total 0 ⟪b,x⟫ with hp|hp
  · apply mul_le_mul_of_nonneg_right _ hp
    apply hj.strict.monotoneOn (hs.pos ha hx) (ht.pos ha hx)
    change value a h (y - s • b) x ≤ value a h (y - t • b) x
    rw [he,he]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hst (mul_nonneg (ha.pos x).le hp)) _
  apply mul_le_mul_of_nonpos_right _ hp
  apply hj.strict.monotoneOn (ht.pos ha hx) (hs.pos ha hx)
  change value a h (y - t • b) x ≤ value a h (y - s • b) x
  rw [he,he]
  exact add_le_add_right (mul_le_mul_of_nonpos_right hst (mul_nonpos_of_nonneg_of_nonpos
    (ha.pos x).le hp)) _

theorem density_le_trunc (ha : Weight a) (hJ : Weight J) (hj : Increasing j)
    (hi : Inside R h y) (hs : Safe R δ a h b y) (hx : x ∈ disk n R) :
    density a J j h y b x ≤ density a J (trunc j δ) h y b x := by
  unfold density trunc
  rcases le_total ⟪b,x⟫ 0 with hp|hp
  · rw [max_eq_right (hs x hx hp).le]
  have hv := hi.pos ha hx
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hj.strict.monotoneOn hv (hv.trans_le (le_max_right _ _)) (le_max_right _ _)) hp)
      (mul_pos (ha.pos x) (hJ.pos x)).le

end CapillaryCM.Center
