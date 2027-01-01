import CapillaryCM.Center.Reflection

/-! # The strict sign of the truncated moment at a boundary point -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


theorem integral_strict (hR : 0 < R) (hf : ContinuousOn f (disk n R))
    (hh : ContinuousOn h (disk n R)) (h₁ : ∀ x ∈ disk n R, f x ≤ h x)
    (h₂ : ∃ x ∈ disk n R, f x < h x) :
    ∫ x in disk n R, f x < ∫ x in disk n R, h x := by
  obtain ⟨x,hx,hlt⟩ := h₂
  exact lt_of_not_ge fun hi => hlt.ne (eqOn_of_integral_le hR hf hh h₁ hi hx)

theorem integral_reflect_neg (hR : 0 < R) (hb : b ≠ 0) (hf : Continuous f)
    (hle : ∀ x ∈ disk n R, 0 ≤ ⟪b,x⟫ → f x ≤ -f (reflect b x))
    (hlt : ∃ x ∈ disk n R, f x < -f (reflect b x)) :
    ∫ x in disk n R, f x < 0 := by
  have he : ∀ x ∈ disk n R, f x ≤ -f (reflect b x) := by
    intro x hx
    rcases le_total 0 ⟪b,x⟫ with hp|hp
    · exact hle x hx hp
    have hh := hle _ ((mem_reflect b x).mpr hx) (by rw [inner_reflect hb]; exact neg_nonneg.mpr hp)
    rw [reflect_involutive] at hh
    linarith only [hh]
  have hh := integral_strict (h:=fun x => -f (reflect b x)) hR hf.continuousOn
    (hf.comp (reflect b).continuous).neg.continuousOn he hlt
  rw [integral_neg, integral_isometry] at hh
  linarith

theorem neg_density_reflect (ha : Weight a) (hJ : Weight J) (hb : b ≠ 0)
    (j : ℝ → ℝ) (h : E n → ℝ) (y x : E n) :
    -density a J j h y b (reflect b x) =
    j (value a h y (reflect b x)) * ⟪b,x⟫ * (a x * J x) := by
  unfold density
  rw [inner_reflect hb, ha.radial ((reflect b).norm_map x), hJ.radial ((reflect b).norm_map x),
    mul_neg,neg_mul,neg_neg]

theorem cont_value (ha : Weight a) (hc : Continuous h) :
    Continuous (fun p : E n × E n => value a h p.1 p.2) :=
  (ha.cont.comp continuous_snd).mul ((hc.comp continuous_snd).sub
    (continuous_fst.inner continuous_snd))

theorem cont_value_at (ha : Weight a) (hc : Continuous h) (y : E n) :
    Continuous (value a h y) := ha.cont.mul (hc.sub (continuous_const.inner continuous_id))

theorem boundary_sign (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : Increasing j) (hh : Support R h) (hy : y ∈ base R h) (hne : ¬ Inside R h y) :
    ∃ b : E n, ∃ δ > 0, (∀ x ∈ disk n R, ⟪b,x⟫ ≤ 0 → δ < value a h y x) ∧
      moment R a J (trunc j δ) h y b < 0 := by
  obtain ⟨z,hz⟩ := hh.interior
  obtain ⟨b,hu,hb',hpos⟩ := inward_unit hy hz hne
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  obtain ⟨he,hopp⟩ := hh.opposite hR hy hu hb'
  have ha' : 0 < value a h y (-(R • b)) := mul_pos (ha.pos _) hopp
  let S := disk n R ∩ {x | ⟪b,x⟫ ≤ 0}
  have hS : IsCompact S := (disk_compact n R).inter_right
    (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  obtain ⟨c,hc,hc'⟩ := compact_positive hS (cont_value_at ha hh.cont y).continuousOn
    (fun x hx => mul_pos (ha.pos x) (lt_of_le_of_ne (sub_nonneg.mpr (hy x hx.1))
      (fun he => (hpos x hx.1 he.symm).not_ge hx.2)))
  obtain ⟨δ,hδ,hl⟩ := exists_between (lt_min hc ha')
  obtain ⟨hδ',hminus⟩ := lt_min_iff.mp hl
  have hneg : ∀ x ∈ disk n R, ⟪b,x⟫ ≤ 0 → δ < value a h y x :=
    fun x hx hx' => hδ'.trans_le (hc' x ⟨hx,hx'⟩)
  refine ⟨b,δ,hδ,hneg,integral_reflect_neg hR hb
    (cont_density ha hJ (hj.cont_trunc hδ) hh.cont y b) ?_ ?_⟩
  · intro x hx hp
    rw [neg_density_reflect ha hJ hb]
    apply mul_le_mul_of_nonneg_right _ (mul_pos (ha.pos x) (hJ.pos x)).le
    apply mul_le_mul_of_nonneg_right _ hp
    apply hj.mono_trunc hδ
    unfold value
    rw [ha.radial ((reflect b).norm_map x)]
    exact mul_le_mul_of_nonneg_left (hh.reflect_le hb' hx hp) (ha.pos x).le
  let x := R • b
  have hx : x ∈ disk n R := mem_disk.mpr (by
    rw [show x = R • b from rfl,norm_smul,hu,mul_one,Real.norm_of_nonneg hR.le])
  have hp := hpos x hx he
  have hflip : reflect b x = -(R • b) := by
    rw [reflect_formula,show x = R • b from rfl,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hu,one_pow,mul_one,div_one,mul_smul,two_smul]
    abel
  refine ⟨x,hx,?_⟩
  rw [neg_density_reflect ha hJ hb]
  apply mul_lt_mul_of_pos_right _ (mul_pos (ha.pos x) (hJ.pos x))
  apply mul_lt_mul_of_pos_right _ hp
  have he' : value a h y x = 0 := by rw [value,he,mul_zero]
  rw [trunc,he',max_eq_left hδ.le,trunc,hflip,max_eq_right hminus.le]
  exact hj.strict hδ (hδ.trans hminus) hminus

end CapillaryCM.Center
