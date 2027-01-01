import CapillaryCM.Full.Space

/-! # The inverse theorem on closed linear subspaces -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace
open Matrix
open scoped Matrix.Norms.Elementwise



variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : Submodule ℝ V} {B : Submodule ℝ W}
    {x : A} {F : V → W} {L : V →L[ℝ] W} {P : V → Prop}

theorem restrict_strict (G : A → B) (D : A →L[ℝ] B)
    (hd : HasStrictFDerivAt F L x.val) (he : ∀ᶠ u in 𝓝 x, (G u).val = F u.val)
    (hl : ∀ v, (D v).val = L v.val) : HasStrictFDerivAt G D x := by
  have hh := hd.comp x A.subtypeL.hasStrictFDerivAt
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at hh ⊢
  intro c hc
  have h₁ := (continuous_fst.tendsto (x,x)).eventually he
  have h₂ := (continuous_snd.tendsto (x,x)).eventually he
  filter_upwards [hh hc,h₁,h₂] with p hp hp₁ hp₂
  change ‖(G p.1).val - (G p.2).val - (D (p.1-p.2)).val‖ ≤ _
  rw [hp₁,hp₂,hl]
  exact hp

/-- Inverse maps on the two subspaces. The forward map is defined on the
whole subspace. The inverse identities hold near x and its image. -/
def InverseNear (A : Submodule ℝ V) (B : Submodule ℝ W) (F : V → W) (P : V → Prop)
    (x : A) : Prop :=
  ∃ (G : A → B) (H : B → A) (e : A ≃L[ℝ] B),
    (∀ v : A, (G v).val = F v.val) ∧ P x.val ∧
    HasStrictFDerivAt G (e : A →L[ℝ] B) x ∧
    HasStrictFDerivAt H (e.symm : B →L[ℝ] A) (G x) ∧
    (∀ᶠ f in 𝓝 (G x), P (H f).val ∧ G (H f) = f) ∧
    ∀ᶠ v in 𝓝 x, H (G v) = v

theorem subspace_inverse [CompleteSpace A] [CompleteSpace B]
    (hd : HasStrictFDerivAt F L x.val) (D : A →L[ℝ] B) (hl : ∀ v, (D v).val = L v.val)
    (hb : Function.Bijective D) (hp : ∀ᶠ v in 𝓝 x.val, P v) (hf : ∀ v ∈ A, F v ∈ B) :
    InverseNear A B F P x := by
  let G (u : A) : B := ⟨F u.val,hf _ u.property⟩
  have he (v : A) : (G v).val = F v.val := rfl
  have hU : ∀ᶠ v in 𝓝 x, P v.val := (continuous_subtypeVal.tendsto _).eventually hp
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  have hh : HasStrictFDerivAt G (e : A →L[ℝ] B) x :=
    restrict_strict G D hd (Eventually.of_forall he) hl
  let H := HasStrictFDerivAt.localInverse G e x hh
  have ht : Tendsto H (𝓝 (G x)) (𝓝 x) := by
    have hg : Tendsto H (𝓝 (G x)) (𝓝 (H (G x))) := hh.to_localInverse.continuousAt.tendsto
    rwa [show H (G x) = x from hh.eventually_left_inverse.self_of_nhds] at hg
  exact ⟨G,H,e,he,hU.self_of_nhds,hh,hh.to_localInverse,
    (ht.eventually hU).and hh.eventually_right_inverse,hh.eventually_left_inverse⟩

theorem InverseNear.range (h : InverseNear A B F P x) :
    ∀ᶠ f in 𝓝 (F x.val), f ∈ B → ∃ v ∈ A, P v ∧ F v = f := by
  obtain ⟨G,H,_,he,_,_,_,hr,_⟩ := h
  have hg : ∀ᶠ f in 𝓝 (G x), ∃ v ∈ A, P v ∧ F v = f.val := by
    filter_upwards [hr] with f hf
    exact ⟨_,(H f).property,hf.1,(he (H f)).symm.trans (congrArg Subtype.val hf.2)⟩
  rw [nhds_subtype _ _,eventually_comap,he x] at hg
  exact hg.mono fun f h hf' => h ⟨f,hf'⟩ rfl

end CapillaryLp.FullDisk
