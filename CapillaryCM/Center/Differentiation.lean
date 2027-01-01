import CapillaryCM.Center.Improper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation under the cap integral
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : E n → X} {ψ : ℝ → ℝ}

def valueD (a : E n → ℝ) (x : E n) : E n →L[ℝ] ℝ := a x • -(innerSL ℝ x)

theorem valueD_apply (a : E n → ℝ) (x b : E n) : valueD a x b = -(a x * ⟪b,x⟫) := by
  change a x * -⟪x,b⟫ = _
  rw [real_inner_comm,mul_neg]

theorem value_hasD (a h : E n → ℝ) (x y : E n) :
    HasFDerivAt (fun z => value a h z x) (valueD a x) y := by
  have he : (fun z => value a h z x) = a x • (fun z => h x - (innerSL ℝ x) z) := by
    funext z
    change a x * (h x - ⟪z,x⟫) = a x * (h x - ⟪x,z⟫)
    rw [real_inner_comm]
  rw [he]
  exact (((innerSL ℝ x).hasFDerivAt).const_sub (h x)).const_smul (a x)

def factor (a : E n → ℝ) (K : E n → X) (x : E n) :=
  (valueD a x).smulRight (K x)

theorem factor_cont (ha : Weight a) (hK : Continuous K) : Continuous (factor a K) := by
  have hv : Continuous (valueD a) := ha.cont.smul (innerSL ℝ).continuous.neg
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) X).continuous.comp hv).clm_apply hK

def weighted (R : ℝ) (a : E n → ℝ) (K : E n → X) (ψ : ℝ → ℝ) (h : E n → ℝ) (y : E n) :=
  ∫ x in disk n R, ψ (value a h y x) • K x

theorem weighted_integrable (ha : Weight a) (hK : Continuous K) (hj : ContinuousOn j (Ioi 0))
    (hc : Continuous h) (hy : Inside R h y) :
    IntegrableOn (fun x => j (value a h y x) • K x) (disk n R) volume :=
  ((hj.comp (cont_value_at ha hc y).continuousOn
    (fun x hx => mul_pos (ha.pos x) (hy x hx))).smul hK.continuousOn).integrableOn_compact
      (disk_compact n R)

theorem weighted_deriv (ha : Weight a) (hK : Continuous K) (hj : ContinuousOn j (Ioi 0))
    (hψ : ∀ s > 0, HasDerivAt ψ (j s) s) (hc : Continuous h) (hy : Inside R h y) :
    HasFDerivAt (weighted R a K ψ h) (weighted R a (factor a K) j h y) y := by
  let U := {z | Inside R h z}
  let F (z x : E n) := ψ (value a h z x) • K x
  let G (z x : E n) := j (value a h z x) • factor a K x
  have hm : MapsTo (fun p => value a h p.1 p.2) (U ×ˢ disk n R) (Ioi 0) :=
    fun p hp => mul_pos (ha.pos p.2) (hp.1 _ hp.2)
  have he (z) (hz : z ∈ U) (x) (hx : x ∈ disk n R) :
      HasFDerivAt (fun w => F w x) (G z x) z := by
    have hh := ((hψ _ (mul_pos (ha.pos x) (hz x hx))).comp_hasFDerivAt z
      (value_hasD a h x z)).smul_const (K x)
    refine hh.congr_fderiv ?_
    ext b
    change (j (value a h z x) * valueD a x b) • K x =
      j (value a h z x) • valueD a x b • K x
    rw [smul_smul]
  have hψ' : ContinuousOn ψ (Ioi 0) :=
    fun s hs => (hψ s hs).continuousAt.continuousWithinAt
  have hF : ContinuousOn (Function.uncurry F) (U ×ˢ disk n R) :=
    (hψ'.comp (cont_value ha hc).continuousOn hm).smul (hK.comp continuous_snd).continuousOn
  have hG : ContinuousOn (Function.uncurry G) (U ×ˢ disk n R) :=
    (hj.comp (cont_value ha hc).continuousOn hm).smul
      ((factor_cont ha hK).comp continuous_snd).continuousOn
  have hs := disk_compact n R
  have hv := hasFDerivAt_integral_of_continuousOn_fderiv (F:=F) (μ:=volume) (𝕜:=ℝ)
    (x₀:=y) (u:=U) ((inside_open hc).mem_nhds hy) hs hs.measurableSet hs.measure_lt_top.ne
    (Subset.refl _) hF (fun x hx z hz => (he z hz x hx).differentiableAt.differentiableWithinAt)
    (hG.congr (fun p hp => (he _ hp.1 _ hp.2).fderiv))
  refine hv.congr_fderiv ?_
  exact setIntegral_congr_fun hs.measurableSet (fun x hx => (he _ hy x hx).fderiv)

theorem weighted_continuous (ha : Weight a) (hK : Continuous K)
    (hj : ContinuousOn j (Ioi 0)) (hc : Continuous h) :
    ContinuousOn (weighted R a K j h) {z | Inside R h z} := by
  intro y hy
  obtain ⟨δ,hδ,hd⟩ := eventually_positive (X:=Unit) (t:=()) (H:=fun _ => h) ha
    (hc.comp continuous_snd) (show Inside R h y from hy)
  have hj' : Continuous (trunc j δ) := hj.comp_continuous (continuous_const.max continuous_id)
    (fun _ => hδ.trans_le (le_max_left _ _))
  have hh : Continuous (weighted R a K (trunc j δ) h) :=
    continuous_parametric_integral_of_continuous
      (f:=fun z x => trunc j δ (value a h z x) • K x)
      ((hj'.comp (cont_value ha hc)).smul (hK.comp continuous_snd)) (disk_compact n R)
  have ht : Tendsto (fun z : E n => ((),z)) (𝓝 y) (𝓝 ((),y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  apply ContinuousAt.continuousWithinAt
  refine hh.continuousAt.congr ?_
  filter_upwards [ht.eventually hd] with z hz
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
  rw [trunc,max_eq_right (hz x hx).le]

theorem weighted_C1 (ha : Weight a) (hK : Continuous K)
    (hj : ContinuousOn j (Ioi 0)) (hψ : ∀ s > 0, HasDerivAt ψ (j s) s)
    (hc : Continuous h) :
    ContDiffOn ℝ 1 (weighted R a K ψ h) {z | Inside R h z} := by
  have hd (z) (hz : Inside R h z) := weighted_deriv ha hK hj hψ hc hz
  rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen (inside_open hc)]
  exact ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,by simp,
    contDiffOn_zero.mpr ((weighted_continuous ha (factor_cont ha hK) hj hc).congr
      (fun z hz => (hd z hz).fderiv))⟩

theorem weighted_apply (ha : Weight a) (hK : Continuous K) (hj : ContinuousOn j (Ioi 0))
    (hc : Continuous h) (hy : Inside R h y) (b : E n) :
    weighted R a (factor a K) j h y b =
      ∫ x in disk n R, j (value a h y x) • (valueD a x b • K x) :=
  ContinuousLinearMap.integral_apply
    (weighted_integrable ha (factor_cont ha hK) hj hc hy) b

end CapillaryCM.Center
