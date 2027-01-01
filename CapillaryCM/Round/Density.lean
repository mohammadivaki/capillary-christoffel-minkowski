import CapillaryCM.Round.Area
import CapillaryLp.Young
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The regular capillary area measure

We compare the two densities in the inverse Gauss coordinates. Equality
of the measures implies equality of the continuous densities, also at the rim.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

def HasDensity (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1))
    (Φ : E (n+1) → ℝ) : Prop :=
  ∀ W : Set (E (n+1)), MeasurableSet W → areaOn θ Γ ν W =
    ∫ q in unitCap n θ ∩ W, Wide.weight θ q * Φ q ∂μHE[n]

theorem area_chart (hθ : Angle θ) (Φ : E (n+1) → ℝ)
    {A : Set (E n)} (hm : MeasurableSet A) (ha : A ⊆ disk n (radius θ)) :
    (∫ q in unitCap n θ ∩ (modelPoint θ '' A), Wide.weight θ q * Φ q ∂μHE[n]) =
      ∫ x in A, (scale x ^ n * Wide.weight θ (modelPoint θ x)) * Φ (modelPoint θ x) := by
  have hb := model_bijective n hθ
  have he := TauCeti.integral_image_eq_integral_normDet_fderiv_smul hm
    (fun x _ => (Wide.model_smooth n θ).differentiable (by simp) x)
    (fun x _ => by rw [model_D]; exact stereo_rank x) (hb.injOn.mono ha)
    (fun q => Wide.weight θ q * Φ q)
  rw [finrank_euclideanSpace_fin] at he
  have hi : modelPoint θ '' A ⊆ unitCap n θ := (hb.mapsTo.mono_left ha).image_subset
  rw [inter_eq_self_of_subset_right hi]
  refine he.trans (setIntegral_congr_fun hm fun _ _ => ?_)
  rw [model_D,stereo_normDet,smul_eq_mul,mul_assoc]

/-- The factor ℓ is positive on the whole cap for every contact angle. -/
theorem HasDensity.unique (h : HasDensity θ Γ ν Φ) (h' : HasDensity θ Γ ν σ)
    (hθ : Angle θ) (hf : ContinuousOn (Φ ∘ modelPoint θ) (disk n (radius θ)))
    (hg : ContinuousOn (σ ∘ modelPoint θ) (disk n (radius θ))) :
    EqOn Φ σ (unitCap n θ) := by
  let D := disk n (radius θ)
  let J := fun x : E n => scale x ^ n * Wide.weight θ (modelPoint θ x)
  have hc : Continuous J := ((scale_smooth n).continuous.pow n).mul
    ((weight_cont n θ).comp (Wide.model_smooth n θ).continuous)
  have hu := hc.continuousOn.mul hf
  have hv := hc.continuousOn.mul hg
  have hd : IsCompact D := disk_compact n _
  have hb := model_bijective n hθ
  have he : EqOn (fun x => J x * Φ (modelPoint θ x)) (fun x => J x * σ (modelPoint θ x)) D := by
    refine Measure.eqOn_of_ae_eq (μ:=volume) ?_ hu hv (disk_dense n (radius_pos hθ))
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (hu.integrableOn_compact (μ:=volume) hd) (hv.integrableOn_compact (μ:=volume) hd)
    intro A hA _
    have hm := hA.inter hd.measurableSet
    have hs : A ∩ D ⊆ D := inter_subset_right
    have hi := hm.image_of_continuousOn_injOn
      (Wide.model_smooth n θ).continuous.continuousOn (hb.injOn.mono hs)
    have ht := (h _ hi).symm.trans (h' _ hi)
    rw [area_chart hθ Φ hm hs,area_chart hθ σ hm hs] at ht
    rw [Measure.restrict_restrict hA]
    exact ht
  intro q hq
  obtain ⟨x,hx,rfl⟩ := hb.surjOn hq
  have hj : 0 < J x := mul_pos (pow_pos (scale_pos _) _) (weight_positive hθ (hb.mapsTo hx))
  exact mul_left_cancel₀ hj.ne' (he hx)

theorem HasDensity.congr (h : HasDensity θ Γ ν Φ) (hθ : Angle θ)
    (he : EqOn Φ σ (unitCap n θ)) : HasDensity θ Γ ν σ := by
  intro W hW
  exact (h W hW).trans (setIntegral_congr_fun ((unitCap_compact n hθ).measurableSet.inter hW)
    fun _ hq => congrArg (_ * ·) (he hq.1))

end CapillaryCM.Round
