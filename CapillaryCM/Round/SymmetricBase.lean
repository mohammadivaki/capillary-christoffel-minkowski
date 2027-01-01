import CapillaryCM.Round.SteinerMoment

/-! # Remark 4.5 on an origin-symmetric base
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

variable {p d : E (n+1)} {t M δ : ℝ}

open Double (mirror mirror_apply unionSet reflected)

def sphericalSteiner (K : Solid (n+1)) :=
  (volume.real (ball (0:E (n+1)) 1))⁻¹ • ∫ p in sphere 0 1, K.innerSupportFun p • p ∂μHE[n]

theorem sphericalSteiner_zero
    (hm : ∀ b, (∫ p in sphere 0 1, linearMoment K b p ∂μHE[n]) = 0) :
    sphericalSteiner K = 0 := by
  let F := fun p => K.innerSupportFun p • p
  have hc : Continuous F := K.lipschitzWith_innerSupportFun.continuous.smul continuous_id
  have hi := hc.continuousOn.integrableOn_compact
    (μ:=Steiner.angular (E (n+1))) (isCompact_sphere 0 1)
  rw [IntegrableOn,← sphere_angular,Measure.restrict_restrict isClosed_sphere.measurableSet,
    inter_self] at hi
  apply ext_inner_left ℝ
  intro b
  rw [sphericalSteiner,real_inner_smul_right,inner_zero_right,← integral_inner (𝕜:=ℝ) hi]
  have he (p : E (n+1)) : ⟪b,F p⟫ = linearMoment K b p := by
    unfold F linearMoment
    rw [real_inner_smul_right,real_inner_comm,mul_comm]
  simp_rw [he,hm,mul_zero]

theorem remark_4_5_identity (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hb : BalancedOnCap θ (capSupport θ Γ ν)) (b : E n) :
    (∫ p in sphere 0 1, linearMoment (reflected K) (horizontal b) p ∂μHE[n]) =
      ∫ p in middle n θ, linearMoment (reflected K) (horizontal b) p ∂μHE[n] := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hs := he.supported hθ.angle h (fun _ _ => hu.contDiffAt)
  exact (hs.doubled hn hθ).horizontal_identity hn hθ b
    (hs.horizontal_moment hn hθ hu.continuous he hb b)

theorem remark_4_5 (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hb : BalancedOnCap θ (capSupport θ Γ ν))
    (ha : ∀ a ∈ sectionBase K, -a ∈ sectionBase K) :
    Doubled K ∧ sphericalSteiner (reflected K) = 0 ∧
    ∀ q ∈ unitCap n θ, 0 < capSupport θ Γ ν q := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hs := he.supported hθ.angle h (fun _ _ => hu.contDiffAt)
  have hd := hs.doubled hn hθ
  have hm := hs.zero_moment hn hθ hu.continuous he hb ha
  have hi := h.interior.mono (interior_mono
    (show (K : Set (E (n+1))) ⊆ ↑(reflected K) from fun _ hp => hd.mem.mpr (Or.inl hp)))
  refine ⟨hd,sphericalSteiner_zero hm,fun q hq => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ.angle).surjOn hq
  have hp := steiner_support hi hm (stereo_unit x)
  rw [hd.upper_support h.upper (hθ.cos.trans ((stereo_region hθ.angle).mpr hx).2),
    hs.support_eq hx] at hp
  exact hp.trans_eq (he hx)

end CapillaryCM.Round
