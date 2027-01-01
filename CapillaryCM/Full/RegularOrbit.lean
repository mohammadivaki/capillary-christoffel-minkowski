import CapillaryCM.Full.Jets
import CapillaryLp.Velocity

/-! # Smooth dependence along rotations

Adapted from the motion and shifted equation proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}
    {v : Solution n R α} {b : H n R α (E n)} {t : X} {T : End n}

def gradientAction (b : H n R α (E n)) (v : Solution n R α) (T : End n) :=
  post angularEval (HolderSpace.prodMkL (gradL v.val,applyTo b T))

theorem gradientAction_apply (v : Solution n R α) (T : End n) (p : disk n R) :
    gradientAction b v T p = (v.val p).2.1 (T (b p)) := by
  unfold gradientAction
  rw [(post_smooth (G:=angularEval) (f:=HolderSpace.prodMkL (gradL v.val,applyTo b T))
    (fun _ => Eventually.of_forall fun _ => angular_eval_smooth.contDiffAt)).2.self_of_nhds p]
  simp only [HolderSpace.prodMkL_apply,angularEval,gradL_apply,applyTo_eq]

def velocity (b : H n R α (E n)) (v : Solution n R α) : End n →L[ℝ] H n R α ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := gradientAction b v
    map_add' := by
      intro A B
      exact HolderSpace.ext fun p => by simp [gradientAction_apply]
    map_smul' := by
      intro c A
      exact HolderSpace.ext fun p => by simp [gradientAction_apply] }

theorem velocity_smooth (b : H n R α (E n)) : ContDiff ℝ ∞ (velocity b) := by
  rw [contDiff_clm_apply_iff]
  intro T
  have hc : ContDiff ℝ ∞ (post (α:=α) (X:=disk n R) (angularEval (n:=n))) :=
    contDiff_iff_contDiffAt.mpr fun _ => (post_smooth (G:=angularEval) fun _ =>
      Eventually.of_forall fun _ => angular_eval_smooth.contDiffAt).1
  exact hc.comp (HolderSpace.prodMkL.contDiff.comp
    ((gradL.contDiff.comp (space n R α).subtypeL.contDiff).prodMk contDiff_const))

theorem velocity_apply (hR : 0 < R) (hb : ∀ p : disk n R, b p = p) (v : Solution n R α)
    (T : End n) (p : disk n R) : velocity b v T p = fderiv ℝ (lift v) p (T p) := by
  change gradientAction b v T p = _
  rw [gradientAction_apply,hb,jet_at hR]

theorem velocity_rotated (hR : 0 < R) (hb : ∀ p : disk n R, b p = p) (h : Ortho T)
    (he : EqOn (lift v) (u ∘ T) (disk n R)) (hu : C2 R u)
    (A : End n) (p : disk n R) :
    velocity b v (transposeEnd n T ∘L A) p = fderiv ℝ u (T p) (A p) := by
  rw [velocity_apply hR hb,disk_deriv_eq hR p.2 ((lift_c2 hR _).diff p.2)
    ((h.reg hu).diff p.2) he,fderiv_comp _ (hu.diff (h.mem p.2)) T.differentiableAt,
    T.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    h.transpose_right]

def angularDerivative (b : H n R α (E n)) (U : X → Solution n R α) (O : X → End n) (t : X) :=
  velocity b (U t) ∘L (ContinuousLinearMap.compL ℝ (E n) (E n) (E n)
    (transposeEnd n (O t)) ∘L fderiv ℝ O t)

theorem angularDerivative_reg (h : Motion O) (hc : ContDiffAt ℝ (m : WithTop ℕ∞) U 0)
    (b : H n R α (E n)) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (angularDerivative b U O) 0 := by
  have ho := h.smooth.of_le (by simp : (m:WithTop ℕ∞) ≤ ∞)
  have he := (transposeEnd n).contDiff.contDiffAt.comp 0 ho
  have hd := h.smooth.fderiv_right (by simp : (m:WithTop ℕ∞) + 1 ≤ ∞)
  exact (((velocity_smooth b).of_le (by simp : (m:WithTop ℕ∞) ≤ ∞)).contDiffAt.comp 0 hc).clm_comp
    (((ContinuousLinearMap.compL ℝ (E n) (E n) (E n)).contDiff.contDiffAt.comp 0 he).clm_comp hd)

theorem motion_deriv (hR : 0 < R) (hu : C2 R u) (h : Motion O)
    (he : ∀ᶠ t in 𝓝 0, EqOn (lift (U t)) (u ∘ (O t)) (disk n R))
    (hb : ∀ p : disk n R, b p = p) :
    ∀ᶠ t in 𝓝 0, ∀ p : disk n R, HasFDerivAt (fun r => value (U r) p)
      (HolderSpace.evalCLM p ∘L angularDerivative b U O t) t := by
  filter_upwards [h.orthogonal,diff_near h.smooth,eventually_eventually_nhds.mpr he] with t ht hd ht'
  intro p
  let L : End n →L[ℝ] E n := ContinuousLinearMap.apply ℝ _ (p:E n)
  have hh := (hu.diff (ht.mem p.2)).hasFDerivAt.comp (f:=fun r => O r p) t
    (L.hasFDerivAt.comp t hd.hasFDerivAt)
  have heq : HolderSpace.evalCLM p ∘L angularDerivative b U O t =
      fderiv ℝ u (O t p) ∘L (L ∘L fderiv ℝ O t) := by
    ext z
    exact velocity_rotated hR hb ht ht'.self_of_nhds hu (fderiv ℝ O t z) p
  rw [heq]
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [ht'] with r hr
  rw [value_apply,jet_at hR]
  exact hr p.2

theorem motion_gain (hR : 0 < R) (ha : α ≤ 1) (hu : C2 R u) (h : Motion O)
    (he : ∀ᶠ t in 𝓝 0, EqOn (lift (U t)) (u ∘ (O t)) (disk n R))
    (hc : ContDiffAt ℝ (m:WithTop ℕ∞) U 0) :
    ContDiffAt ℝ (m+1:WithTop ℕ∞) (fun t => value (U t)) 0 := by
  obtain ⟨b,hb⟩ := pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id
  exact holder_succ (angularDerivative_reg h hc b) (motion_deriv hR hu h he hb)

theorem start_motion (h : Motion O) (u : Solution n R α) (hR : 0 < R)
    (hβ : 0 < β) (hb : β < α) :
    ∃ V : X → Solution n R β, ContDiffAt ℝ 0 V 0 ∧ V 0 = inclusion hb.le u ∧
      ∀ᶠ t in 𝓝 0, EqOn (lift (V t)) (lift u ∘ O t) (disk n R) := by
  have hex (t : X) : ∃ v : Solution n R α, ‖v‖ ≤ 2 * ‖u‖ ∧
      (Ortho (O t) → EqOn (lift v) (lift u ∘ O t) (disk n R)) := by
    by_cases ht : Ortho (O t)
    · obtain ⟨v,hv,hv'⟩ := rotated_solution ht hR (hβ.trans hb) u
      exact ⟨v,hv',fun _ => hv⟩
    exact ⟨0,by simp,fun h => (ht h).elim⟩
  choose v hv he using hex
  have hh : v 0 = u := by
    apply solution_ext hR
    have hu := he 0 h.orthogonal.self_of_nhds
    rw [h.base] at hu
    exact hu
  refine ⟨fun t => inclusion hb.le (v t),contDiffAt_zero.mpr ?_,by simp only [hh],?_⟩
  · have hc : ∀ᶠ t in 𝓝 0, ContinuousAt (fun r => inclusion hb.le (v r)) t := by
      filter_upwards [diff_near h.smooth,eventually_eventually_nhds.mpr h.orthogonal] with t ht ht'
      apply inclusion_tendsto_of_pointwise hR hb hv
      intro x hx
      rw [he _ ht'.self_of_nhds hx]
      have hd := ((lift_cd hR u).continuous.continuousAt.comp
        (ht.continuousAt.clm_apply (continuousAt_const (y:=x))))
      exact hd.tendsto.congr' (ht'.mono fun _ hr => (he _ hr hx).symm)
    exact ⟨_,hc,fun _ ht => ht.continuousWithinAt⟩
  · filter_upwards [h.orthogonal] with t ht
    rw [lift_inclusion]
    exact he _ ht

def SmoothRotations (R : ℝ) (α : ℝ≥0) (f : E n → ℝ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V → End n}, Motion P →
    ∃ W : V → Solution n R α, OrbitFamily f P W

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {u : Solution n R α}

theorem Level.motion (h : Level k a g u) (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiffOn ℝ ∞ g (disk n R))
    (hO : Motion O) (he : ∀ᶠ t in 𝓝 0, EqOn (lift (U t)) (lift u ∘ O t) (disk n R))
    (h0 : U 0 = u) (hc : ContDiffAt ℝ 0 U 0) : ContDiffAt ℝ ∞ U 0 := by
  obtain ⟨b,hb⟩ := exists_model (R:=R) n ha.le
  let c : ℝ := 1/2
  have hck : c < k := by unfold c; linarith [(show (1:ℝ) ≤ k by exact_mod_cast hk)]
  have hw := h.weak_shift hR (by norm_num : 0 < c) hck hb
  obtain ⟨G,hG,hleft,_⟩ := inverse_exists hw.pos (hw.bijective hR hα ha hk hkn)
  obtain ⟨F,hF,hF'⟩ := data_orbit hR ha.le hg
  let Y (t : X) := (F (O t),value (U t))
  have hs : ContDiffAt ℝ ∞ (shiftData (a-c)) (Y 0) := by
    apply shiftData_smooth
    intro p
    simp only [Y,h0,value_apply,jet_at hR]
    exact h.pos _ p.2
  have hh : ∀ᶠ t in 𝓝 0, curvature k ((c,b),U t) = shiftData (a-c) (Y t) := by
    filter_upwards [hO.orthogonal,he] with t ht he'
    exact (h.rotate hR ht he').curv_shift hR hb (hF' _ ht) _
  have hG' : ContDiffAt ℝ ∞ G (shiftData (a-c) (Y 0)) := by
    rw [← hh.self_of_nhds,h0]
    exact hG
  have hl : Tendsto U (𝓝 0) (𝓝 u) := by rw [← h0]; exact hc.continuousAt.tendsto
  have hfix : U =ᶠ[𝓝 0] (G ∘ shiftData (a-c)) ∘ Y := by
    filter_upwards [hl.eventually hleft,hh] with t ht ht'
    exact (congrArg G ht').symm.trans ht |>.symm
  have hi := hG'.comp (Y 0) hs
  rw [contDiffAt_infty]
  intro j
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    rw [Nat.cast_succ]
    have hV := motion_gain hR ha.le (lift_c2 hR u) hO he ih
    have hD := (hF.contDiffAt.comp 0 hO.smooth).of_le (by simp : (j:WithTop ℕ∞)+1 ≤ ∞)
    have hY : ContDiffAt ℝ (j+1:WithTop ℕ∞) Y 0 := hD.prodMk hV
    exact ((hi.of_le (by simp : (j:WithTop ℕ∞)+1 ≤ ∞)).comp 0 hY).congr_of_eventuallyEq hfix

theorem Level.rotations (h : Level k a g u) (hR : 0 < R) (hβ : 0 < β) (hb : β < α)
    (hα : α ≤ 1) (hk : 1 ≤ k) (hkn : k ≤ n) (hg : ContDiffOn ℝ ∞ g (disk n R)) :
    SmoothRotations R β (lift u) := by
  intro X _ _ O ho
  obtain ⟨V,hV,h0,he⟩ := start_motion ho u hR hβ hb
  refine ⟨V,ho,?_,he⟩
  apply (h.lower hb.le).motion hR hβ (hb.trans_le hα) hk hkn hg ho _ h0 hV
  simpa only [lift_inclusion] using he

end CapillaryLp.FullDisk
