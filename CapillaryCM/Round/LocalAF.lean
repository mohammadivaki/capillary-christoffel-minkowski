import CapillaryCM.Round.FirstVariation
import CapillaryCM.SignedAF

/-! # The local Aleksandrov–Fenchel inequality on the translated cap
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

variable {Ψ : E (n+1) → ℝ}

def Qpair (θ : ℝ) (k : ℕ) (σ Ψ Φ : E (n+1) → ℝ) :=
  capIntegral θ (fun q => Ψ q * Qk θ k σ Φ q)

theorem AffineRep.pair (he : AffineRep θ σ u) (hf : AffineRep θ Φ v)
    (hg : AffineRep θ Ψ g) (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hv : C2 (Real.tan θ) v) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : ContDiffOn ℝ 2 σ (unitCap n θ)) (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) :
    Qpair θ k σ Ψ Φ =
      integralPair (Real.tan θ) g (mixedVariation k u (model (Real.tan θ)) v) := by
  rw [Qpair,capIntegral_chart hθ]
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  simp only [Wide.pull,Function.comp_apply,hg.eq hx,he.Qk hf hθ hu hv hk hkn hs hc hx,
    sphericalDensity]
  field_simp [(w_pos x).ne',(Hess_w_pos x).det_pos.ne']

theorem AffineRep.homothetic (he : AffineRep θ σ u) (hf : AffineRep θ Φ v)
    (hθ : Acute θ) (a : ℝ) :
    (∃ L : E n →L[ℝ] ℝ, EqOn v (a • u + ⇑L) (disk n (Real.tan θ))) ↔
      ∃ p ∈ ground n, ∀ q ∈ unitCap n θ, Φ q = a * σ q + ⟪p,q⟫ := by
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨z,hz⟩ := (InnerProductSpace.toDual ℝ (E n)).surjective L
    refine ⟨horizontal z,horizontal_ground z,fun q hq => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    rw [real_inner_comm,horizontal_zeta,he.eq hx,hf.eq hx,hL hx,← hz]
    change (a * u x + ⟪z,x⟫) / w x = _
    rw [add_div,mul_div_assoc]
  rintro ⟨p,hp,h⟩
  obtain ⟨⟨z,t⟩,rfl⟩ := (ambient n).surjective p
  have ht : t = 0 := (vertical_component (z,t)).symm.trans hp
  subst t
  refine ⟨(InnerProductSpace.toDual ℝ (E n) z),fun x hx => ?_⟩
  have hh := h _ ((zeta_bijective n hθ).mapsTo hx)
  change Φ (zeta _ x) = a * σ (zeta _ x) + ⟪horizontal z,zeta _ x⟫ at hh
  rw [hf.eq hx,he.eq hx,real_inner_comm,horizontal_zeta,← mul_div_assoc,← add_div] at hh
  exact (div_left_inj₀ (w_pos x).ne').mp hh

theorem AffineRep.equality_iff (he : AffineRep θ σ u) (hf : AffineRep θ Φ v) (hθ : Acute θ) :
    (∃ (a : ℝ) (L : E n →L[ℝ] ℝ), EqOn v (a • u + ⇑L) (disk n (Real.tan θ))) ↔
      ∃ (a : ℝ) (p : E (n+1)), p ∈ ground n ∧
        ∀ q ∈ unitCap n θ, Φ q = a * σ q + ⟪p,q⟫ := by
  exact exists_congr (fun a => he.homothetic hf hθ a)

theorem local_af (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (he : AffineRep θ σ u) (hu : Cap (Real.tan θ) u) (hs : ContDiffOn ℝ 2 σ (unitCap n θ))
    (hf : CapillaryFunction θ Φ) :
    Qpair θ k σ σ Φ = Qpair θ k σ Φ σ ∧
    Qpair θ k σ σ σ * Qpair θ k σ Φ Φ ≤ Qpair θ k σ Φ σ ^ 2 ∧
    (Qpair θ k σ σ σ * Qpair θ k σ Φ Φ = Qpair θ k σ Φ σ ^ 2 ↔
      ∃ (a : ℝ) (p : E (n+1)), p ∈ ground n ∧
        ∀ q ∈ unitCap n θ, Φ q = a * σ q + ⟪p,q⟫) := by
  obtain ⟨v,hv,hV⟩ := AffineRep.extend hθ hf.regular
  rw [he.pair hV he hθ hu.reg hv hk hkn hs hf.regular,
    he.pair he hV hθ hu.reg hu.reg hk hkn hs hs,
    he.pair he he hθ hu.reg hu.reg hk hkn hs hs,
    he.pair hV hV hθ hu.reg hv hk hkn hs hf.regular,
    mixedVariation_left hk hkn,← he.equality_iff hV hθ]
  exact signed_af hθ.tan_pos hk hkn hu (model_cap n _) hv (hV.robin hθ hv hf)

theorem capillary_af_acute (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : CapillarySurface θ Γ K ν) (hf : CapillaryFunction θ Φ) :
    let s := capSupport θ Γ ν
    Qpair θ k s s Φ = Qpair θ k s Φ s ∧
    Qpair θ k s s s * Qpair θ k s Φ Φ ≤ Qpair θ k s Φ s ^ 2 ∧
    (Qpair θ k s s s * Qpair θ k s Φ Φ = Qpair θ k s Φ s ^ 2 ↔
      ∃ (a : ℝ) (p : E (n+1)), p ∈ ground n ∧
        ∀ q ∈ unitCap n θ, Φ q = a * s q + ⟪p,q⟫) := by
  obtain ⟨u,hu,_,hg,_,_⟩ := affine_of_surface h (by omega) hθ
  have he : AffineRep θ (capSupport θ Γ ν) u :=
    (show Supports (Real.tan θ) Γ (support u) from hg.symm ▸ hu.supports).unique (support_pull h hθ)
  exact local_af hθ hk hkn he hu ((support_smooth h (of_acute hθ)).of_le (by simp)) hf

end CapillaryCM.Round
