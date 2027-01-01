import CapillaryCM.Full.Weak
import CapillaryLp.RotateLevel

/-! # Orthogonal changes of variable in the equation

Adapted from the rotation and level set proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {T S : E n →L[ℝ] E n} {u : E n → ℝ}

theorem data_orbit (hR : 0 < R) (ha : α ≤ 1) (hu : ContDiffOn ℝ ∞ u (disk n R)) :
    ∃ F : (E n →L[ℝ] E n) → Target n R α, ContDiff ℝ ∞ F ∧
      ∀ T, Ortho T → ∀ p : disk n R, (F T).val p = u (T p) := by
  obtain ⟨g,hg,hgu⟩ := extend_disk hR hu
  obtain ⟨b,hb⟩ := pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id
  have hc : ContDiff ℝ ∞ (post (α:=α) (X:=disk n R) g) :=
    contDiff_iff_contDiffAt.mpr fun _ => (post_smooth (G:=g) fun _ =>
      Eventually.of_forall fun _ => hg.contDiffAt).1
  refine ⟨fun T => project (post g (applyTo b T)),
    project.contDiff.comp (hc.comp (applyTo b).contDiff),?_⟩
  intro T h p
  change post g (applyTo b T) p = _
  rw [(post_smooth (G:=g) (f:=applyTo b T) (fun _ =>
    Eventually.of_forall fun _ => hg.contDiffAt)).2.self_of_nhds p,
    applyTo_eq,hb,id_eq,hgu (h.mem p.2)]

theorem rotated_solution (h : Ortho T) (hR : 0 < R) (hα : 0 < α) (v : Solution n R α) :
    ∃ z : Solution n R α, EqOn (lift z) (lift v ∘ T) (disk n R) ∧ ‖z‖ ≤ 2 * ‖v‖ := by
  let f (x : E n) := rotateJet T (raw v.val (T x))
  have hf : HolderOnWith ‖v‖₊ α f (disk n R) := by
    refine HolderOnWith.of_dist_le fun x hx y hy => (h.rotateJet_dist _ _).trans ?_
    have he := (raw_holder v.val).dist_le (h.mem hx) (h.mem hy)
    rw [h.dist_eq] at he
    exact he
  let F := pack α (hf.continuousOn hα) hf
  have hc := lift_c2 hR v
  have hj : IsJet F := by
    refine isJet_of_fields (h.reg hc) (h.robin hc (lift_robin hR _)) ?_
    intro p
    dsimp only [F,pack_apply,f]
    rw [raw_apply _ (h.mem p.2),jet_at hR,fderiv_comp _ (hc.diff (h.mem p.2)) T.differentiableAt,
      T.hasFDerivAt.fderiv,DiskSpace.D2_linear _ (hc _ (h.mem p.2))]
    rfl
  let z : Solution n R α := ⟨F,hj⟩
  refine ⟨z,fun x hx => ?_,?_⟩
  · rw [lift_in _ hx,raw_apply _ hx,value_apply]
    change (rotateJet T (raw v.val (T x))).1 = _
    rw [raw_apply _ (h.mem hx),jet_at hR]
    rfl
  · rw [two_mul]
    exact pack_bound (hf.continuousOn hα) hf (norm_nonneg v) fun x hx =>
      (h.rotateJet_bound _).trans (raw_bound _ (h.mem hx))

theorem inclusion_tendsto_of_pointwise {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Solution n R α} {v : Solution n R α} {M : ℝ} (hR : 0 < R)
    (h : β < α) (hb : ∀ i, ‖f i‖ ≤ M)
    (hp : ∀ x ∈ disk n R, Tendsto (fun i => lift (f i) x) l (𝓝 (lift v x))) :
    Tendsto (fun i => inclusion h.le (f i)) l (𝓝 (inclusion h.le v)) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨u,w,hw,hu⟩ := bounded_subsequence (u:=fun j => f (s j)) h (fun _ => hb _)
  have he : u = v := by
    apply solution_ext hR
    intro x hx
    have hl := (eval_limit hu ⟨x,hx⟩).fst_nhds
    simp only [jet_at hR] at hl
    exact tendsto_nhds_unique hl ((hp _ hx).comp (hs.comp hw.tendsto_atTop))
  exact ⟨w,he ▸ hu⟩

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {u v w₀ : Solution n R α}

structure Level (k : ℕ) (a : ℝ) (g : E n → ℝ) (u : Solution n R α) : Prop where
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 (lift u) x b b
  pos : Pos u
  rhs : Positive R g
  eq : ∀ x ∈ disk n R, area k (lift u) x = g x * lift u x ^ a

theorem Level.lower (h : Level k a g u) (hb : β ≤ α) : Level k a g (inclusion hb u) :=
  ⟨by simpa using h.convex,by simpa [Pos] using h.pos,h.rhs,by simpa using h.eq⟩

theorem exists_model (n : ℕ) (ha : α ≤ 1) :
    ∃ b : Solution n R α, EqOn (lift b) (model R) (disk n R) :=
  bundle_c3 ha (fun _ _ => ((model_smooth R).of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).contDiffAt)
    (model_cap n R).robin

theorem model_mixed (hR : 0 < R) (k : ℕ) (hw : EqOn (lift w₀) (model R) (disk n R))
    (hx : x ∈ disk n R) (f : E n → ℝ) : mixedHess k f (lift w₀) x = area k f x := by
  rw [area,mixedHess,mixedHess,disk_Hess_eq hR (lift_c2 hR _) (model_cap _ _).reg hw hx,Hess_model]

theorem Level.weak (h : Level k a g u) (hR : 0 < R) (ha : 0 < a) (hak : a < k)
    (hw : EqOn (lift w₀) (model R) (disk n R)) : WeakInput k ((a,w₀),u) := by
  refine ⟨h.convex,h.pos,strict_of_eq hR (model_cap _ _) (model_positive _ hR) hw,ha,hak,?_⟩
  intro x hx
  rw [model_mixed hR k hw hx,h.eq _ hx]
  exact mul_pos (h.rhs _ hx) (Real.rpow_pos_of_pos (h.pos _ hx) _)

theorem curvature_model (hR : 0 < R) (hw : EqOn (lift w₀) (model R) (disk n R))
    (hp : Pos u) (k : ℕ) (a : ℝ) (p : disk n R) :
    (curvature k ((a,w₀),u)).val p = area k (lift u) p / lift u p ^ a := by
  rw [curvature_apply hR k (z:=((a,w₀),u)) hp,density,model_mixed hR k hw p.2,
    Real.rpow_neg (hp _ p.2).le,div_eq_mul_inv,mul_comm]

theorem Level.curv (h : Level k a g u) (hR : 0 < R)
    (hw : EqOn (lift w₀) (model R) (disk n R)) (p : disk n R) :
    (curvature k ((a,w₀),u)).val p = g p := by
  rw [curvature_model hR hw h.pos,h.eq _ p.2,mul_div_cancel_right₀ _
    (Real.rpow_pos_of_pos (h.pos _ p.2) _).ne']

variable {T : E n →L[ℝ] E n}

theorem rotate_area (h : Ortho T) (hR : 0 < R) (k : ℕ)
    (hv : EqOn (lift v) (lift u ∘ T) (disk n R)) (hx : x ∈ disk n R) :
    area k (lift v) x = area k (lift u) (T x) := by
  have hc := lift_c2 hR u
  unfold CapillaryLp.area mixedHess
  rw [disk_Hess_eq hR (lift_c2 hR _) (h.reg hc) hv hx,DiskSpace.Hess_linear _ (hc _ (h.mem hx)),
    ← h.w_conjugate x,conjugate_apply,conjugate_apply,md_congr,h.det_sq,one_mul]

theorem Level.rotate (h : Level k a g u) (hR : 0 < R) (ht : Ortho T)
    (hv : EqOn (lift v) (lift u ∘ T) (disk n R)) : Level k a (g ∘ T) v := by
  refine ⟨?_,fun x hx => (h.pos _ (ht.mem hx)).trans_eq (hv hx).symm,
    fun x hx => h.rhs _ (ht.mem hx),?_⟩
  · intro x hx b
    have hc := lift_c2 hR u
    rw [← form_Hess (lift_c2 hR _ _ hx),disk_Hess_eq hR (lift_c2 hR _) (ht.reg hc) hv hx,
      form_Hess (ht.reg hc _ hx),DiskSpace.D2_linear T (hc _ (ht.mem hx))]
    exact h.convex _ (ht.mem hx) _
  · intro x hx
    rw [rotate_area ht hR k hv hx,h.eq _ (ht.mem hx),hv hx]
    rfl

theorem Level.curv_shift (h : Level k a g u) (hR : 0 < R)
    (hw : EqOn (lift w₀) (model R) (disk n R)) {f : Target n R α} (hf : ∀ p : disk n R, f.val p = g p)
    (c : ℝ) : curvature k ((c,w₀),u) = shiftData (a-c) (f,value u) := by
  refine Subtype.ext (HolderSpace.ext fun p => ?_)
  rw [curvature_model hR hw h.pos,h.eq _ p.2,shiftData_apply hR h.pos,hf,
    Real.rpow_sub (h.pos _ p.2),mul_div_assoc]

theorem Level.weak_shift {c : ℝ} (h : Level k a g u) (hR : 0 < R) (hc : 0 < c) (hck : c < k)
    (hw : EqOn (lift w₀) (model R) (disk n R)) : WeakInput k ((c,w₀),u) := by
  refine ⟨h.convex,h.pos,strict_of_eq hR (model_cap _ _) (model_positive _ hR) hw,hc,hck,?_⟩
  intro x hx
  rw [model_mixed hR k hw hx,h.eq _ hx]
  exact mul_pos (h.rhs _ hx) (Real.rpow_pos_of_pos (h.pos _ hx) _)

end CapillaryLp.FullDisk
