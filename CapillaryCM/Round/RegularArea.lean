import CapillaryCM.Round.Density
import CapillaryCM.Green.Identity

/-! # The regular case of the capillary Minkowski problem, p. 3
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

open Matrix

/-- Continuity of the determinant in inverse Gauss coordinates. -/
theorem determinant_continuous (hθ : Angle θ) (hs : CapillaryFunction θ σ) :
    ContinuousOn (roundSigma θ n σ ∘ modelPoint θ) (disk n (radius θ)) := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ hs.regular
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  have hd : Continuous (fun H : Mat n => H.det) := continuous_id.matrix_det
  refine (hd.comp_continuousOn (tensor_cont hc)).congr (fun x hx => ?_)
  rw [Function.comp_apply,he.sigma hθ hc hx le_rfl,scaled_zero,md_top,Nat.choose_self,
    Nat.cast_one,one_mul]
  rfl

theorem HasDensity.of_surface (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) :
    HasDensity θ Γ ν (roundSigma θ n (capSupport θ Γ ν)) := by
  intro W hW
  rw [area_density hθ h hW]
  refine setIntegral_congr_fun ((unitCap_compact n hθ).measurableSet.inter hW) fun q hq => ?_
  rw [reciprocal_curvature hθ h hq.1,mul_one_div]

theorem density_iff (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hc : ContinuousOn Φ (unitCap n θ)) :
    HasDensity θ Γ ν Φ ↔
      ∀ q ∈ unitCap n θ, 1 / gaussCurvature Γ ν (inverseNormal θ Γ ν q) = Φ q := by
  have hd := HasDensity.of_surface hθ h
  have he (q : E (n+1)) (hq : q ∈ unitCap n θ) := reciprocal_curvature hθ h hq
  constructor
  · intro hm q hq
    have hu := hd.unique hm hθ (determinant_continuous hθ (lemma_2_2_boundary hθ h))
      (hc.comp (Wide.model_smooth n θ).continuous.continuousOn (model_bijective n hθ).mapsTo)
    exact (he _ hq).symm.trans (hu hq)
  exact fun H => hd.congr hθ (fun q hq => (he q hq).trans (H q hq))

/-- The area measure has density ℓ/f if and only if the Gauss curvature,
as a function of the capillary normal, is f. -/
theorem regular_measure_iff (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hc : ContinuousOn Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q) :
    (∀ W : Set (E (n+1)), MeasurableSet W → areaOn θ Γ ν W =
      ∫ q in unitCap n θ ∩ W, Wide.weight θ q / Φ q ∂μHE[n]) ↔
    ∀ q ∈ unitCap n θ, gaussCurvature Γ ν (inverseNormal θ Γ ν q) = Φ q := by
  have hi : ContinuousOn (fun q => 1 / Φ q) (unitCap n θ) :=
    continuousOn_const.div hc (fun _ hq => (hp _ hq).ne')
  simpa only [HasDensity,div_eq_mul_inv,one_mul,_root_.inv_inj] using density_iff hθ h hi

end CapillaryCM.Round
