import CapillaryCM.Center.Existence

/-! # Strict monotonicity and uniqueness of the center -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


theorem exists_positive (hR : 0 < R) (hb : b ≠ 0) : ∃ x ∈ disk n R, 0 < ⟪b,x⟫ := by
  by_contra! h
  exact (mul_pos (norm_pos_iff.mpr hb) hR).not_ge (dual_estimate hR _ h)

theorem strict_moment (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hc : Continuous h) (hy : Inside R h y) (hz : Inside R h z)
    (hb : b ≠ 0) {t : ℝ} (ht : 0 < t) (he : z-y = t • b) :
    moment R a J j h z b < moment R a J j h y b := by
  have hd (x) : value a h y x - value a h z x = a x * (t * ⟪b,x⟫) := by
    unfold value gap
    rw [← mul_sub,sub_sub_sub_cancel_left,← inner_sub_left,he,real_inner_smul_left]
  have hl (x) (hx : x ∈ disk n R) (hp : 0 < ⟪b,x⟫) :
      density a J j h z b x < density a J j h y b x := by
    have hh := sub_pos.mp ((hd x).symm ▸ mul_pos (ha.pos x) (mul_pos ht hp) :
      0 < value a h y x - value a h z x)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
      (hj.strict (hz.pos ha hx) (hy.pos ha hx) hh) hp) (mul_pos (ha.pos x) (hJ.pos x))
  refine integral_strict hR (hz.cont_density ha hJ hj hc b)
    (hy.cont_density ha hJ hj hc b) ?_ ?_
  · intro x hx
    rcases lt_or_ge 0 ⟪b,x⟫ with hp|hp
    · exact (hl x hx hp).le
    have hh : value a h y x ≤ value a h z x := sub_nonpos.mp
      ((hd x).trans_le (mul_nonpos_of_nonneg_of_nonpos (ha.pos x).le
        (mul_nonpos_of_nonneg_of_nonpos ht.le hp)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right
      (hj.strict.monotoneOn (hy.pos ha hx) (hz.pos ha hx) hh) hp) (mul_pos (ha.pos x) (hJ.pos x)).le
  obtain ⟨x,hx,hp⟩ := exists_positive hR hb
  exact ⟨x,hx,hl x hx hp⟩

theorem Centered.unique (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hc : Continuous h)
    (hy : Centered R a J j h y) (hz : Centered R a J j h z) : y = z := by
  by_contra hn
  have hh := strict_moment hR ha hJ hj hc hy.1 hz.1 (sub_ne_zero.mpr (Ne.symm hn))
    one_pos (one_smul ℝ _).symm
  rw [hz.2,hy.2] at hh
  exact lt_irrefl _ hh

theorem Centered.minimum (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hh : Support R h) (hy : Centered R a J j h y) :
    IsMinOn (improper R a J j h) (base R h) y := by
  obtain ⟨z,hz,hm⟩ := Center.minimum hR ha hJ hj hh
  rwa [hy.unique hR ha hJ hj hh.cont (min_centered hR ha hJ hj hh hz hm)]

theorem unique_center (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hh : Support R h) :
    ∃! y, Centered R a J j h y := by
  obtain ⟨y,hy⟩ := exists_center hR ha hJ hj hh
  exact ⟨y,hy,fun _ hz => hz.unique hR ha hJ hj hh.cont hy⟩

/-- For the quadratic functional the moment equation makes sense at
every origin. Its sole solution is the interior point found above. -/
theorem square_unique_anywhere (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hc : Continuous h) (hy : ∀ b, moment R a J id h y b = 0)
    (hz : ∀ b, moment R a J id h z b = 0) : y = z := by
  by_contra hn
  let b := z - y
  have he (x : E n) :
      density a J id h y b x - density a J id h z b x =
      (a x * ⟪b,x⟫ ^ 2) * (a x * J x) := by
    unfold density value gap b
    rw [inner_sub_left]
    simp only [id_eq]
    ring
  have hi : moment R a J id h z b < moment R a J id h y b := by
    refine integral_strict hR (cont_density ha hJ continuous_id hc z b).continuousOn
      (cont_density ha hJ continuous_id hc y b).continuousOn
      (fun x _ => sub_nonneg.mp ((mul_nonneg (mul_nonneg (ha.pos x).le (sq_nonneg _))
        (mul_pos (ha.pos x) (hJ.pos x)).le).trans_eq (he x).symm)) ?_
    obtain ⟨x,hx,hp⟩ := exists_positive hR (show b ≠ 0 from sub_ne_zero.mpr (Ne.symm hn))
    exact ⟨x,hx,sub_pos.mp ((mul_pos (mul_pos (ha.pos x) (sq_pos_of_pos hp))
      (mul_pos (ha.pos x) (hJ.pos x))).trans_eq (he x).symm)⟩
  rw [hz,hy] at hi
  exact lt_irrefl _ hi

end CapillaryCM.Center
