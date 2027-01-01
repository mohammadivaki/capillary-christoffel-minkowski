import CapillaryCM.Holder.Range

/-! # The transformation Φ and its linearization on the cap
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

open CapillaryLp.Wide (unitCap zeta_bijective roundSigma)
open Round (AffineRep CapillaryFunction)
variable {θ : ℝ} {σ Φ : E (n+1) → ℝ} {C : Condition n}

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Submodule ℝ V} {T : Submodule ℝ W}
    {U : V →L[ℝ] H n (Real.tan θ) α ℝ} {D : W →L[ℝ] H n (Real.tan θ) α ℝ}
    {M : HolderModel n (Real.tan θ) α (m+2) ℝ} {N : HolderModel n (Real.tan θ) α m ℝ}
    {Z : V →ₗ[ℝ] (E n → ℝ)}

variable {ρ : V → E (n+1) → ℝ} {δ : W → E (n+1) → ℝ} {z : V}

/-- The transformation Φ of §5, in the two Banach spaces with condition C.
The function F is defined on the whole of B₁. Only the assertions about
the inverse and the isomorphism of the derivative are local. -/
structure LocalPhi (θ : ℝ) (k m : ℕ) (α : ℝ≥0) (C : Condition n)
    (ρ : V → E (n+1) → ℝ) (δ : W → E (n+1) → ℝ) (p : V) : Prop where
  dom : CapSpace θ (B₁ θ m α C) ρ
  target : CapSpace θ (B₂ θ m α C) δ
  definite : Definite θ (ρ p)
  inverse : ∃ (F : V → W) (G : W → V) (L : V ≃L[ℝ] W),
    (∀ v, EqOn (roundSigma θ k (ρ v)) (δ (F v)) (unitCap n θ)) ∧
    (∀ v, EqOn (Round.linearized θ k (ρ p) (ρ v)) (δ (L v)) (unitCap n θ)) ∧
    HasStrictFDerivAt F (L : V →L[ℝ] W) p ∧
    HasStrictFDerivAt G (L.symm : W →L[ℝ] V) (F p) ∧
    (∀ᶠ f in 𝓝 (F p), Definite θ (ρ (G f)) ∧ F (G f) = f) ∧
    ∀ᶠ v in 𝓝 p, G (F v) = v

theorem LocalPhi.range (h : LocalPhi θ k m α C ρ δ z) {b : W}
    (hb : EqOn (roundSigma θ k (ρ z)) (δ b) (unitCap n θ)) :
    ∀ᶠ f in 𝓝 b, ∃ v, Definite θ (ρ v) ∧
      EqOn (roundSigma θ k (ρ v)) (δ f) (unitCap n θ) := by
  obtain ⟨F,G,_,hf,_,_,_,hr,_⟩ := h.inverse
  rw [h.target.inj b (F z) (hb.symm.trans (hf z))]
  filter_upwards [hr] with f h
  exact ⟨G f,h.1,by simpa only [h.2] using hf (G f)⟩

theorem LocalPhi.maps (h : LocalPhi θ k m α C ρ δ z) (v : V) :
    B₂ θ m α C (roundSigma θ k (ρ v)) := by
  obtain ⟨F,_,_,hf,_⟩ := h.inverse
  exact (h.target.mem _).mpr ⟨_,(hf v).symm⟩

theorem LocalPhi.bijective_linearization (h : LocalPhi θ k m α C ρ δ z)
    (Φ : E (n+1) → ℝ) (hf : B₂ θ m α C Φ) :
    ∃! v, EqOn (Round.linearized θ k (ρ z) (ρ v)) Φ (unitCap n θ) := by
  obtain ⟨_,_,L,_,hl,_⟩ := h.inverse
  obtain ⟨b,hb⟩ := (h.target.mem _).mp hf
  refine ⟨L.symm b,(hl _).trans (by rw [L.apply_symm_apply]; exact hb),fun v hv => ?_⟩
  apply L.injective
  rw [L.apply_symm_apply]
  exact h.target.inj _ _ (((hl _).symm.trans hv).trans hb.symm)

theorem data_eval (k : ℕ) {q : E (n+1)} (hθ : Acute θ) (hq : q ∈ unitCap n θ) :
    ∃ J : space T D N →L[ℝ] ℝ, ∀ b : space T D N, J b = datum k b q := by
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  let p : disk n (Real.tan θ) := ⟨x,hx⟩
  let L := ContinuousLinearMap.fst ℝ W N.Carrier ∘L (space T D N).subtypeL
  let J := HolderSpace.evalCLM p ∘L D ∘L L
  refine ⟨((n.choose k : ℝ) / (Hess w x).det) • J,fun b => ?_⟩
  change (n.choose k : ℝ) / (Hess w x).det * D b.val.1 p = datum k b (zeta _ p.val)
  rw [datum_at,div_mul_eq_mul_div]

set_option maxHeartbeats 600000 in
theorem phi_derivative {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {σ : X → E (n+1) → ℝ}
    {τ : Y → E (n+1) → ℝ} {F : X → Y} {p : X} {L : X →L[ℝ] Y}
    (hs : CapSpace θ (B₁ θ m α C) σ)
    (he : ∀ q ∈ unitCap n θ, ∃ J : Y →L[ℝ] ℝ, ∀ b, J b = τ b q)
    (hf : ∀ v, EqOn (roundSigma θ k (σ v)) (τ (F v)) (unitCap n θ))
    (hd : HasStrictFDerivAt F L p) (v : X) :
    EqOn (Round.linearized θ k (σ p) (σ v)) (τ (L v)) (unitCap n θ) := by
  intro q hq
  obtain ⟨J,hJ⟩ := he q hq
  have hh : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have ha : HasFDerivAt F L (p + (0:ℝ) • v) := by simpa using hd.hasFDerivAt
  have hb : HasDerivAt (fun t : ℝ => J (F (p + t • v))) (J (L v)) 0 :=
    J.hasFDerivAt.comp_hasDerivAt 0 (ha.comp_hasDerivAt 0 hh)
  have heq : (fun t : ℝ => roundSigma θ k (σ p + t • σ v) q) =
      fun t : ℝ => J (F (p + t • v)) := by
    funext t
    rw [← hs.add_smul, hf _ hq, hJ]
  rw [Round.linearized,heq,hb.deriv,hJ]

end CapillaryCM.Holder
