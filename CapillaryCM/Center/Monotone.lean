import CapillaryCM.Center.FirstVariation

/-! # Monotone convergence for the one-sided derivative

Subtract the first integrable density before applying monotone convergence.
This allows the derivative to tend to minus infinity.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


open scoped ENNReal

variable {F : ℕ → E n → ℝ} {S : Set (E n)}

def decrease (F : ℕ → E n → ℝ) (x : E n) : ℝ≥0∞ :=
  ⨆ i : ℕ, ENNReal.ofReal (F 0 x - F i x)

def lowerIntegral (S : Set (E n)) (F : ℕ → E n → ℝ) : EReal :=
  ((∫ x in S, F 0 x) : ℝ) + -((∫⁻ x in S, decrease F x) : EReal)

theorem decreasing_integral (hS : MeasurableSet S)
    (hi : ∀ i, IntegrableOn (F i) S volume) (hm : ∀ x ∈ S, Antitone (fun i => F i x)) :
    Tendsto (fun i => (↑(∫ x in S, F i x) : EReal)) atTop (𝓝 (lowerIntegral S F)) := by
  let G (i : ℕ) (x : E n) := ENNReal.ofReal (F 0 x - F i x)
  have hg (i) : AEMeasurable (G i) (volume.restrict S) :=
    ((hi 0).sub (hi i)).aemeasurable.ennreal_ofReal
  have hh : ∀ᵐ x ∂volume.restrict S, Monotone (fun i => G i x) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact fun i j hij => ENNReal.ofReal_le_ofReal (sub_le_sub_left (hm x hx hij) _)
  have hl := lintegral_tendsto_of_tendsto_of_monotone (F:=decrease F) hg hh
    (hh.mono fun x hx => tendsto_atTop_iSup hx)
  let a := ∫ x in S, F 0 x
  have hk : ContinuousAt (fun p : EReal × EReal => p.1 + p.2)
      ((a:EReal),-((∫⁻ x in S, decrease F x) : EReal)) :=
    EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  refine (hk.tendsto.comp (tendsto_const_nhds.prodMk_nhds
    (EReal.tendsto_coe_ennreal.mpr hl).neg)).congr ?_
  intro i
  have hn : 0 ≤ᵐ[volume.restrict S] (F 0 - F i) := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact sub_nonneg.mpr (hm x hx (Nat.zero_le i))
  have he : (∫⁻ x in S, G i x) = ENNReal.ofReal (∫ x in S, (F 0 - F i) x) :=
    (ofReal_integral_eq_lintegral_ofReal ((hi 0).sub (hi i)) hn).symm
  change (a:EReal) + -((∫⁻ x in S, G i x) : EReal) = _
  rw [he,EReal.coe_ennreal_ofReal,max_eq_left (integral_nonneg_of_ae hn),
    ← EReal.coe_neg,← EReal.coe_add,integral_sub' (hi 0) (hi i)]
  exact congrArg (fun z : ℝ => (z:EReal)) (by unfold a; ring)

theorem integral_le_positive {g : E n → ℝ} (hi : IntegrableOn g S volume) :
    (↑(∫ x in S, g x) : EReal) ≤ ((∫⁻ x in S, ENNReal.ofReal (g x)) : EReal) := by
  let p (x : E n) := max (g x) 0
  have hp : IntegrableOn p S volume := hi.sup (integrable_zero _ _ _)
  have hn : 0 ≤ᵐ[volume.restrict S] p := ae_of_all _ fun _ => le_max_right _ _
  have he : (∫⁻ x in S, ENNReal.ofReal (g x)) = ENNReal.ofReal (∫ x in S, p x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hp hn]
    simp [p,ENNReal.ofReal_max]
  rw [he,EReal.coe_ennreal_ofReal,max_eq_left (integral_nonneg_of_ae hn)]
  exact EReal.coe_le_coe (integral_mono hi hp (fun _ => le_max_left _ _))

theorem lowerIntegral_le (hS : MeasurableSet S) (hi : IntegrableOn (F 0) S volume)
    (hf : IntegrableOn f S volume)
    (h : ∀ x ∈ S, ENNReal.ofReal (F 0 x - f x) ≤ decrease F x) :
    lowerIntegral S F ≤ (↑(∫ x in S, f x) : EReal) := by
  have hl := integral_le_positive (hi.sub hf)
  rw [integral_sub' hi hf] at hl
  have h₁ : (((∫ x in S, F 0 x) - ∫ x in S, f x : ℝ) : EReal) ≤
      ((∫⁻ x in S, decrease F x) : EReal) :=
    hl.trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae
      ((ae_restrict_mem hS).mono fun x hx => h _ hx)))
  unfold lowerIntegral
  refine (add_le_add (le_refl _) (EReal.neg_le_neg_iff.mpr h₁)).trans_eq ?_
  rw [← EReal.coe_neg,← EReal.coe_add]
  exact congrArg (fun z : ℝ => (z:EReal)) (by ring)

end CapillaryCM.Center
