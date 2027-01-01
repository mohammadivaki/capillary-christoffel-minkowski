import CapillaryCM.Powers
import CapillaryCM.Round.LocalAF

/-! # The integral inequality in the proof of uniqueness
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

def mixedIntegral (θ : ℝ) (k : ℕ) (σ Φ : E (n+1) → ℝ) : ℝ :=
  capIntegral θ (fun q => Φ q * roundSigma θ k σ q)

theorem AffineRep.mixedIntegral_eq (he : AffineRep θ σ u) (hf : AffineRep θ Φ v)
    (hθ : Acute θ) (hu : C2 (Real.tan θ) u) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : ContDiffOn ℝ 2 σ (unitCap n θ)) :
    mixedIntegral θ k σ Φ =
      (n.choose k:ℝ) * integralPair (Real.tan θ) v (mixedHess k u (model (Real.tan θ))) := by
  have hh := he.pair he hf hθ hu hu hk hkn hs hs
  rw [mixedVariation_left hk hkn] at hh
  rw [← hh,mixedIntegral,Qpair,capIntegral,capIntegral,← integral_const_mul]
  refine setIntegral_congr_fun (unitCap_compact n (of_acute hθ)).measurableSet fun q _ => ?_
  rw [Qk_diagonal hk hkn,mul_left_comm]

theorem minkowski_inequality (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hf : CapillaryFunction θ Φ)
    (hp : ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < tensor θ σ q b b)
    (hq : ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < tensor θ Φ q b b) :
    0 < mixedIntegral θ k σ σ ∧
    mixedIntegral θ k σ σ ^ ((k:ℝ)/(k+1)) * mixedIntegral θ k Φ Φ ^ (1/(k+1:ℝ)) ≤
      mixedIntegral θ k σ Φ ∧
    (mixedIntegral θ k σ σ ^ ((k:ℝ)/(k+1)) * mixedIntegral θ k Φ Φ ^ (1/(k+1:ℝ)) =
      mixedIntegral θ k σ Φ ↔
      ∃ a : ℝ, 0 < a ∧ ∃ p ∈ ground n, ∀ q ∈ unitCap n θ, Φ q = a * σ q + ⟪p,q⟫) := by
  obtain ⟨u,hu,he⟩ := AffineRep.extend hθ hs.regular
  obtain ⟨v,hv,hg⟩ := AffineRep.extend hθ hf.regular
  let U : Caps n (Real.tan θ) := ⟨u,he.cap hθ hu hs hp⟩
  let V : Caps n (Real.tan θ) := ⟨v,hg.cap hθ hv hf hq⟩
  have hw := model_cap n (Real.tan θ)
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hpos := mixed_integral_pos hθ.tan_pos hk hkn U U hw
  obtain ⟨h,h'⟩ := mixed_integral_power hθ.tan_pos hk hkn U V hw
  obtain ⟨h₁,h₂⟩ := power_to_roots hpos (mixed_integral_pos hθ.tan_pos hk hkn V V hw)
    (mixed_integral_pos hθ.tan_pos hk hkn U V hw) hc h
  rw [he.mixedIntegral_eq he hθ hu hk hkn hs.regular,hg.mixedIntegral_eq hg hθ hv hk hkn hf.regular,
    he.mixedIntegral_eq hg hθ hu hk hkn hs.regular]
  refine ⟨mul_pos hc hpos,h₁,(h₂.trans h').trans ?_⟩
  constructor
  · rintro ⟨a,L,ha,hl⟩
    exact ⟨a,ha,(he.homothetic hg hθ a).mp ⟨L,hl⟩⟩
  rintro ⟨a,ha,hl⟩
  obtain ⟨L,hL⟩ := (he.homothetic hg hθ a).mpr hl
  exact ⟨a,L,ha,hL⟩

end CapillaryCM.Round
