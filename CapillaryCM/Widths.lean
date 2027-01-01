import CapillaryCM.StandardSupport

/-! # The width estimate in Lemma 4.6 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {K : Solid (n+1)} {p d : E (n+1)} {M c t a b : ℝ} {D : ℝ≥0}
    {U : ℕ → E n → ℝ} {A : ℕ → Solid (n+1)}


def width (K : Solid (n+1)) (d : E (n+1)) : ℝ :=
  K.innerSupportFun d + K.innerSupportFun (-d)

def minWidth (K : Solid (n+1)) := sInf (width K '' sphere 0 1)

def maxWidth (K : Solid (n+1)) := sSup (width K '' sphere 0 1)

theorem width_nonneg (K : Solid (n+1)) (d : E (n+1)) : 0 ≤ width K d := by
  obtain ⟨p,hp⟩ := K.nonempty
  have hh := add_le_add (ConvexBody.inner_le_innerSupportFun d hp)
    (ConvexBody.inner_le_innerSupportFun (-d) hp)
  simpa only [inner_neg_right,add_neg_cancel,width] using hh

theorem widths_compact (K : Solid (n+1)) : IsCompact (width K '' sphere 0 1) := by
  have hc := K.lipschitzWith_innerSupportFun.continuous
  exact (isCompact_sphere _ _).image (hc.add (hc.comp continuous_neg))

theorem widths_nonempty (K : Solid (n+1)) : (width K '' sphere 0 1).Nonempty :=
  ⟨_,vertical n,mem_sphere_zero_iff_norm.mpr (vertical_unit n),rfl⟩

theorem width_le_max (K : Solid (n+1)) (hd : ‖d‖ = 1) : width K d ≤ maxWidth K :=
  le_csSup (widths_compact K).bddAbove ⟨d,mem_sphere_zero_iff_norm.mpr hd,rfl⟩

theorem min_le_width (K : Solid (n+1)) (hd : ‖d‖ = 1) : minWidth K ≤ width K d :=
  csInf_le (widths_compact K).bddBelow ⟨d,mem_sphere_zero_iff_norm.mpr hd,rfl⟩

theorem max_width_le (hm : ∀ d, ‖d‖ = 1 → |K.innerSupportFun d| ≤ M) :
    maxWidth K ≤ 2 * M := by
  apply csSup_le (widths_nonempty K)
  rintro _ ⟨d,hd,rfl⟩
  have he := mem_sphere_zero_iff_norm.mp hd
  rw [width,two_mul]
  exact add_le_add (le_trans (le_abs_self _) (hm d he))
    (le_trans (le_abs_self _) (hm _ ((norm_neg _).trans he)))

/-- Enclose the body in the box determined by the support planes normal to an
orthonormal basis whose first vector is d. -/
theorem volume_width (K : Solid (n+1)) (hd : ‖d‖ = 1) :
    volume.real (K : Set (E (n+1))) ≤ width K d * maxWidth K ^ n := by
  let e : Fin (n+1) → E (n+1) := fun i => EuclideanSpace.single i 1
  have he : ∀ i, ‖e i‖ = 1 := fun i => by simp [e,PiLp.norm_single]
  let T := (ℝ ∙ (e 0 - d))ᗮ.reflection
  have hT : T (e 0) = d := Submodule.reflection_sub ((he _).trans hd.symm)
  let a := fun i => -K.innerSupportFun (-T (e i))
  let b := fun i => K.innerSupportFun (T (e i))
  have hs : ∀ i, b i - a i = width K (T (e i)) := fun i => by simp [a,b,width]
  have hab : a ≤ b := fun i => sub_nonneg.mp ((hs i).symm ▸ width_nonneg K (T (e i)))
  have ht := (PiLp.volume_preserving_ofLp (Fin (n+1))).comp T.symm.measurePreserving
  have hv := ht.measure_preimage (s:=Icc a b) measurableSet_Icc.nullMeasurableSet
  have hh : (K : Set (E (n+1))) ⊆ (WithLp.ofLp ∘ T.symm) ⁻¹' Icc a b := by
    intro x hx
    have hc : ∀ i, (T.symm x).ofLp i = ⟪x,T (e i)⟫ := by
      intro i
      rw [← T.apply_symm_apply x,T.symm_apply_apply,T.inner_map_map]
      simp [e]
    constructor
    · intro i
      change -K.innerSupportFun (-T (e i)) ≤ (T.symm x).ofLp i
      rw [hc,neg_le]
      simpa only [inner_neg_right] using (ConvexBody.inner_le_innerSupportFun (-T (e i)) hx)
    · intro i
      change (T.symm x).ofLp i ≤ K.innerSupportFun (T (e i))
      rw [hc]
      exact ConvexBody.inner_le_innerSupportFun _ hx
  refine (measureReal_mono (μ:=volume) hh (by rw [hv]; exact isCompact_Icc.measure_lt_top.ne)).trans ?_
  rw [Measure.real,hv,Real.volume_Icc_pi_toReal hab,Fin.prod_univ_succ,hs,hT]
  apply mul_le_mul_of_nonneg_left _ (width_nonneg K d)
  calc
    _ ≤ ∏ _i : Fin n, maxWidth K := Finset.prod_le_prod₀
      (fun i _ => (hs _).symm ▸ width_nonneg K (T (e i.succ)))
      (fun i _ => by rw [hs]; exact width_le_max K ((T.norm_map _).trans (he _)))
    _ = _ := by simp

theorem volume_widths (K : Solid (n+1)) :
    volume.real (K : Set (E (n+1))) ≤ minWidth K * maxWidth K ^ n := by
  obtain ⟨d,hd,he⟩ := (widths_compact K).sInf_mem (widths_nonempty K)
  exact (volume_width K (mem_sphere_zero_iff_norm.mp hd)).trans_eq (congrArg (· * maxWidth K ^ n) he)

theorem min_width_lower (hV : c ≤ volume.real (K : Set (E (n+1))))
    (hM : 0 < M) (hm : ∀ d, ‖d‖ = 1 → |K.innerSupportFun d| ≤ M) :
    c / (2 * M)^n ≤ minWidth K := by
  have hw := (width_nonneg K _).trans (width_le_max K (vertical_unit n))
  have hi : 0 ≤ minWidth K := by
    apply le_csInf (widths_nonempty K)
    rintro _ ⟨d,_,rfl⟩
    exact width_nonneg _ _
  apply (div_le_iff₀ (by positivity : 0 < (2 * M)^n)).mpr
  exact (hV.trans (volume_widths K)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw (max_width_le hm) _) hi)

end CapillaryCM
