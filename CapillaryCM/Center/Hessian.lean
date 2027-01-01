import CapillaryCM.Center.Entropy

/-! # Second variation of the entropy
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


variable {ψ : ℝ → ℝ} {w : E n}

theorem functional_hasD2 (ha : Weight a) (hJ : Weight J) (hψ : Admissible ψ)
    (hc : Continuous h) (hy : Inside R h y) :
    HasFDerivAt (fderiv ℝ (functional R a J ψ h))
      (weighted R a (factor a (factor a J)) (deriv (deriv ψ)) h y) y := by
  refine (weighted_deriv ha (factor_cont ha hJ.cont) hψ.second.1
    (fun s hs => (hψ.second.2 s hs).1) hc hy).congr_of_eventuallyEq ?_
  filter_upwards [(inside_open hc).mem_nhds hy] with z hz
  exact (functional_hasD ha hJ hψ hc hz).fderiv

theorem functional_D2 (ha : Weight a) (hJ : Weight J) (hψ : Admissible ψ)
    (hc : Continuous h) (hy : Inside R h y) (b w : E n) :
    D2 (functional R a J ψ h) y b w =
      ∫ x in disk n R, deriv (deriv ψ) (value a h y x) *
        (a x * ⟪b,x⟫) * (a x * ⟪w,x⟫) * J x := by
  have hh := weighted_integrable ha (factor_cont ha (factor_cont ha hJ.cont)) hψ.second.1 hc hy
  rw [D2,(functional_hasD2 ha hJ hψ hc hy).fderiv,weighted,ContinuousLinearMap.integral_apply hh]
  have hi := (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) b).integrable_comp hh
  erw [ContinuousLinearMap.integral_apply hi]
  refine setIntegral_congr_fun (disk_compact _ _).measurableSet fun x _ => ?_
  change deriv (deriv ψ) (value a h y x) *
    (valueD a x b * (valueD a x w * J x)) = _
  rw [valueD_apply,valueD_apply]
  ring

theorem functional_D2_pos (hR : 0 < R) (ha : Weight a) (hJ : Weight J) (hψ : Admissible ψ)
    (hc : Continuous h) (hy : Inside R h y) (hb : b ≠ 0) :
    0 < D2 (functional R a J ψ h) y b b := by
  have hd := hψ.second.1.comp (cont_value_at ha hc y).continuousOn
    (fun _ hx => hy.pos ha hx)
  have he : Continuous (fun x => a x * ⟪b,x⟫) :=
    ha.cont.mul (continuous_const.inner continuous_id)
  rw [functional_D2 ha hJ hψ hc hy]
  have hz : (0:ℝ) = ∫ _ in disk n R, (0:ℝ) := by simp
  rw [hz]
  refine integral_strict hR continuousOn_const
    (((hd.mul he.continuousOn).mul he.continuousOn).mul hJ.cont.continuousOn) ?_ ?_
  · intro x hx
    rw [mul_assoc (deriv _ _),← sq]
    exact mul_nonneg (mul_nonneg (hψ.second.2 _ (hy.pos ha hx)).2.le (sq_nonneg _)) (hJ.pos x).le
  obtain ⟨x,hx,hp⟩ := exists_positive hR hb
  have hh := mul_pos (ha.pos x) hp
  exact ⟨x,hx,mul_pos (mul_pos (mul_pos (hψ.second.2 _ (hy.pos ha hx)).2 hh) hh) (hJ.pos x)⟩

theorem segment_inside (hy : Inside R h y) (hz : Inside R h z) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Inside R h (y + t • (z-y)) := by
  intro x hx
  have he : gap h (y + t • (z-y)) x = (1-t) * gap h y x + t * gap h z x := by
    unfold gap
    rw [inner_add_left,real_inner_smul_left,inner_sub_left]
    ring
  rw [he]
  rcases ht.1.eq_or_lt with hh|hh
  · rw [← hh]
    simpa using hy x hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hy x hx).le)
    (mul_pos hh (hz x hx))

theorem Centered.strict_min (hR : 0 < R) (ha : Weight a)
    (hJ : Weight J) (hψ : Admissible ψ) (hc : Continuous h)
    (hy : Centered R a J (deriv ψ) h y) (hz : Inside R h z) (hne : y ≠ z) :
    functional R a J ψ h y < functional R a J ψ h z := by
  let b := z-y
  let γ (t : ℝ) := y + t • b
  let F := functional R a J ψ h
  let G (t : ℝ) := fderiv ℝ F (γ t) b
  have hb : b ≠ 0 := sub_ne_zero.mpr hne.symm
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Inside R h (γ t) := segment_inside hy.1 hz ht
  have hd (t : ℝ) : HasDerivAt γ b t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const b).const_add y
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (F ∘ γ) (G t) t := by
    have hh := (functional_hasD ha hJ hψ hc (hi t ht)).differentiableAt
    exact hh.hasFDerivAt.comp_hasDerivAt t (hd t)
  have h₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt G (D2 F (γ t) b b) t := by
    have hh := (functional_hasD2 ha hJ hψ hc (hi t ht)).differentiableAt
    have he := hh.hasFDerivAt.comp_hasDerivAt t (hd t)
    exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp_hasDerivAt t he
  have hh : StrictMonoOn G (Icc (0:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (h₂ t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
    rw [(h₂ t (interior_subset ht)).deriv]
    exact functional_D2_pos hR ha hJ hψ hc (hi _ (interior_subset ht)) hb
  have h₀ : G 0 = 0 := by
    simp only [G,γ,F,zero_smul,add_zero,functional_D ha hJ hψ hc hy.1,hy.2,neg_zero]
  have hm : StrictMonoOn (F ∘ γ) (Icc (0:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (h₁ t ht).continuousAt.continuousWithinAt) (fun t ht => ?_)
    rw [(h₁ t (interior_subset ht)).deriv,← h₀]
    exact hh (left_mem_Icc.mpr zero_le_one) (interior_subset ht)
      ((interior_Icc (a:=(0:ℝ)) (b:=1)) ▸ ht).1
  simpa only [Function.comp_apply,γ,b,F,zero_smul,add_zero,one_smul,add_sub_cancel] using
    hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one

theorem unique_admissible (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hψ : Admissible ψ) (hh : Support R h) :
    ∃! y, Centered R a J (deriv ψ) h y := by
  obtain ⟨y,hy⟩ := exists_center hR ha hJ hψ.derivatives.1 hh
  refine ⟨y,hy,fun z hz => ?_⟩
  by_contra hne
  exact (hz.strict_min hR ha hJ hψ hh.cont hy.1 hne).not_ge
    (hy.strict_min hR ha hJ hψ hh.cont hz.1 (Ne.symm hne)).le

end CapillaryCM.Center
