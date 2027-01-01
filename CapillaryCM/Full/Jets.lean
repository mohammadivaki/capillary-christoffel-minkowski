import CapillaryCM.Full.Rotation
import CapillaryLp.Twist

/-! # Tangential derivatives of solutions

Adapted from the mixed jets and orbits proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

open Classical in
def evalJet (x : E n) : Solution n R α →L[ℝ] Fields n :=
  if hx : x ∈ disk n R then HolderSpace.evalCLM ⟨x,hx⟩ ∘L (space n R α).subtypeL else 0

def evalVal (x : E n) : Solution n R α →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ _ _ ∘L evalJet x
def evalFirst (x : E n) : Solution n R α →L[ℝ] Form n :=
  ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L evalJet x
def evalSecond (x : E n) : Solution n R α →L[ℝ] Bil n :=
  ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L evalJet x

theorem evalJet_eq (hR : 0 < R) (hx : x ∈ disk n R) (v : Solution n R α) :
    evalJet x v = (lift v x,fderiv ℝ (lift v) x,D2 (lift v) x) := by
  rw [evalJet,dite_eq_left hx]
  exact jet_at hR v ⟨x,hx⟩

theorem evalVal_eq (hR : 0 < R) (hx : x ∈ disk n R) (v : Solution n R α) :
    evalVal x v = lift v x := congrArg Prod.fst (evalJet_eq hR hx v)

theorem evalFirst_eq (hR : 0 < R) (hx : x ∈ disk n R) (v : Solution n R α) :
    evalFirst x v = fderiv ℝ (lift v) x := congrArg (fun z => z.2.1) (evalJet_eq hR hx v)

theorem evalSecond_eq (hR : 0 < R) (hx : x ∈ disk n R) (v : Solution n R α) :
    evalSecond x v = D2 (lift v) x := congrArg (fun z => z.2.2) (evalJet_eq hR hx v)

theorem mixed_first (hR : 0 < R) (hs : s ⊆ disk n R) (h : ContDiffAt ℝ ∞ U 0) :
    AllMixed s 1 (fun t x => fderiv ℝ (lift (U t)) x) := by
  have hc (z : Solution n R α) : ContDiffOn ℝ 1 (fun x => evalFirst x z) s :=
    ((lift_cd hR z).fderiv_right (m:=1) (by norm_num)).contDiffOn.congr
      (fun _ hx => evalFirst_eq hR (hs hx) _)
  apply AllMixed.ext (F:=fun t x => evalFirst x (U t))
  · exact fun d => Mixed.eval_family h hc
  · exact fun _ _ hx => (evalFirst_eq hR (hs hx) _).symm

theorem mixed_value (hR : 0 < R) (hs : s ⊆ disk n R) (h : ContDiffAt ℝ ∞ U 0)
    (hc : AllMixed s m (fun t x => fderiv ℝ (lift (U t)) x)) :
    AllMixed s (m+1) (fun t x => lift (U t) x) := by
  have hd (z : Solution n R α) (x : E n) (hx : x ∈ s) :
      HasFDerivWithinAt (fun y => evalVal y z) (evalFirst x z) s x := by
    rw [evalFirst_eq hR (hs hx)]
    exact ((lift_c2 hR z).diff (hs hx)).hasFDerivAt.hasFDerivWithinAt.congr
      (fun _ hy => evalVal_eq hR (hs hy) z) (evalVal_eq hR (hs hx) z)
  have he := hc.ext (G:=fun t x => evalFirst x (U t)) (fun _ _ hx => evalFirst_eq hR (hs hx) _)
  refine AllMixed.ext (F:=fun t x => evalVal x (U t)) (fun d => Mixed.upgrade h hd (he d)) ?_
  exact fun _ _ hx => (evalVal_eq hR (hs hx) _).symm

theorem mixed_second (hR : 0 < R) (hs : s ⊆ disk n R) (h : ContDiffAt ℝ ∞ U 0)
    (hc : AllMixed s m (fun t x => D2 (lift (U t)) x)) :
    AllMixed s (m+1) (fun t x => fderiv ℝ (lift (U t)) x) := by
  have hd (z : Solution n R α) (x : E n) (hx : x ∈ s) :
      HasFDerivWithinAt (fun y => evalFirst y z) (evalSecond x z) s x := by
    rw [evalSecond_eq hR (hs hx)]
    exact ((lift_c2 hR z).diffD (hs hx)).hasFDerivAt.hasFDerivWithinAt.congr
      (fun _ hy => evalFirst_eq hR (hs hy) z) (evalFirst_eq hR (hs hx) z)
  have he := hc.ext (G:=fun t x => evalSecond x (U t)) (fun _ _ hx => evalSecond_eq hR (hs hx) _)
  refine AllMixed.ext (F:=fun t x => evalFirst x (U t)) (fun d => Mixed.upgrade h hd (he d)) ?_
  exact fun _ _ hx => (evalFirst_eq hR (hs hx) _).symm

structure OrbitFamily (u : E n → ℝ) (O : X → End n) (U : X → Solution n R α) : Prop
    extends Motion O where
  regular : ContDiffAt ℝ ∞ U 0
  value : ∀ᶠ t in 𝓝 0, EqOn (lift (U t)) (u ∘ (O t)) (disk n R)

theorem OrbitFamily.center (h : OrbitFamily u O U) : EqOn (lift (U 0)) u (disk n R) := by
  have he := h.value.self_of_nhds
  rw [h.base] at he
  exact he

theorem OrbitFamily.deriv {a : X} {v : Solution n R α} (hR : 0 < R)
    (hx : x ∈ disk n R) (hd : HasDerivAt (fun t : ℝ => U (t • a)) v 0) :
    HasDerivAt (fun t : ℝ => lift (U (t • a)) x) (lift v x) 0 := by
  rw [← evalVal_eq hR hx]
  exact ((evalVal x).hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (evalVal_eq hR hx _).symm)

def Gradients (s : Set (E n)) (m : ℕ) (R : ℝ) (α : ℝ≥0) (u : E n → ℝ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → End n} {F : V → Solution n R α}, OrbitFamily u T F →
      AllMixed s m (fun t x => fderiv ℝ (lift (F t)) x)

theorem gradients_one (hR : 0 < R) (hs : s ⊆ disk n R) (α : ℝ≥0) (u : E n → ℝ) :
    Gradients s 1 R α u := fun h => mixed_first hR hs h.regular

variable {b c : E n}

def tangent (V : X × ℝ → Solution n R α) (t : X) : Solution n R α :=
  fderiv ℝ V (t,0) (0,1)

theorem OrbitFamily.tangent_value (h : OrbitFamily u O U) (hR : 0 < R)
    {V : X × ℝ → Solution n R α} (hb : ‖b‖ = 1)
    (hv : OrbitFamily u (twist O b c) V) :
    ∀ᶠ t in 𝓝 0, ∀ x ∈ disk n R,
      lift (tangent V t) x = fderiv ℝ (lift (U t)) x (skew b c x) := by
  have ht : Tendsto (fun t : X => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.value,ht.eventually (diff_near hv.regular),
    ht.eventually hv.value.eventually_nhds] with t hu hd he
  intro x hx
  have hl : HasDerivAt (fun r : ℝ => (t,r)) (0,1) 0 :=
    (hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)
  have hc : HasDerivAt (fun r => evalVal x (V (t,r))) (evalVal x (tangent V t)) 0 :=
    (evalVal x).hasFDerivAt.comp_hasDerivAt 0 (hd.hasFDerivAt.comp_hasDerivAt _ hl)
  have hf : DifferentiableAt ℝ (lift (U t)) (turn b c 0 x) := by
    rw [turn_zero hb]; exact (lift_c2 hR _).diff hx
  have hg := hf.hasFDerivAt.comp_hasDerivAt 0 (turn_deriv hb c x)
  rw [turn_zero hb] at hg
  rw [← evalVal_eq hR hx]
  refine hc.unique (hg.congr_of_eventuallyEq ?_)
  filter_upwards [hl.continuousAt.eventually he,turn_near hb c] with r hr hT
  rw [evalVal_eq hR hx,hr hx,Function.comp_apply,Function.comp_apply,hu (hT.mem hx)]
  rfl

end CapillaryLp.FullDisk
