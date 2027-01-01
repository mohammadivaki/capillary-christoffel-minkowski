import CapillaryLp.CompactJets

/-! # Hölder spaces for the Robin problem

Adapted from the Banach and CompactJets proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

def target (n : ℕ) (R : ℝ) (α : ℝ≥0) : Submodule ℝ (H n R α ℝ) := ⊤

abbrev Target (n : ℕ) (R : ℝ) (α : ℝ≥0) := ↥(target n R α)

instance (n : ℕ) (R : ℝ) (α : ℝ≥0) : CompleteSpace (Target n R α) :=
  (show IsClosed (target n R α : Set (H n R α ℝ)) from isClosed_univ).completeSpace_coe

def project : H n R α ℝ →L[ℝ] Target n R α :=
  (ContinuousLinearMap.id ℝ _).codRestrict (target n R α) fun _ => Submodule.mem_top

theorem project_eq {f : H n R α ℝ} {g : E n → ℝ} (hf : ∀ p : disk n R, f p = g p)
    (p : disk n R) : (project f).val p = g p := hf p

structure IsJet (u : H n R α (Fields n)) : Prop where
  first : ∀ x ∈ disk n R,
    HasFDerivWithinAt (raw (valL u)) (raw (gradL u) x) (disk n R) x
  second : ∀ x ∈ disk n R,
    HasFDerivWithinAt (raw (gradL u)) (raw (hessL u) x) (disk n R) x
  robin : ∀ x, ‖x‖ = R → raw (gradL u) x x = raw (valL u) x

def space (n : ℕ) (R : ℝ) (α : ℝ≥0) : Submodule ℝ (H n R α (Fields n)) where
  carrier := {u | IsJet u}
  zero_mem' := by
    constructor <;> intro x hx <;> simp only [map_zero,raw_zero,Pi.zero_apply]
    · exact hasFDerivWithinAt_const _ _ _
    · exact hasFDerivWithinAt_const _ _ _
    · rfl
  add_mem' := by
    intro u v (hu : IsJet u) (hv : IsJet v)
    constructor <;> intro x hx <;> simp only [map_add,raw_add,Pi.add_apply]
    · exact (hu.first x hx).add (hv.first x hx)
    · exact (hu.second x hx).add (hv.second x hx)
    · simp [hu.robin x hx,hv.robin x hx]
  smul_mem' := by
    intro t u (hu : IsJet u)
    constructor <;> intro x hx <;> simp only [map_smul,raw_smul,Pi.smul_apply]
    · exact (hu.first x hx).const_smul t
    · exact (hu.second x hx).const_smul t
    · simp [hu.robin x hx]

theorem space_closed (n : ℕ) (R : ℝ) (α : ℝ≥0) :
    IsClosed (space n R α : Set (H n R α (Fields n))) := by
  apply IsSeqClosed.isClosed
  intro a u ha hu
  have h (i) : IsJet (a i) := ha i
  have h₀ := raw_limit ((valL.continuous.tendsto _).comp hu)
  have h₁ := raw_limit ((gradL.continuous.tendsto _).comp hu)
  have h₂ := raw_limit ((hessL.continuous.tendsto _).comp hu)
  refine ⟨fun _ hx => (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
    h₁.tendstoLocallyUniformlyOn (fun i => (h i).first) (fun _ hy => h₀.tendsto_at hy) hx,
    fun _ hx => (disk_convex n R).hasFDerivWithinAt_of_tendstoLocallyUniformlyOn
    h₂.tendstoLocallyUniformlyOn (fun i => (h i).second) (fun _ hy => h₁.tendsto_at hy) hx,
    ?_⟩
  intro x hx
  have hx' := mem_disk.mpr hx.le
  exact tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto _).comp (h₁.tendsto_at hx'))
    ((h₀.tendsto_at hx').congr fun i => ((h i).robin x hx).symm)

abbrev Solution (n : ℕ) (R : ℝ) (α : ℝ≥0) := ↥(space n R α)
instance (n : ℕ) (R : ℝ) (α : ℝ≥0) : CompleteSpace (Solution n R α) :=
  (space_closed n R α).completeSpace_coe

theorem jet (u : Solution n R α) : IsJet u.val := u.property

def value : Solution n R α →L[ℝ] H n R α ℝ := valL ∘L (space n R α).subtypeL
def grad : Solution n R α →L[ℝ] H n R α (Form n) := gradL ∘L (space n R α).subtypeL
def hess : Solution n R α →L[ℝ] H n R α (Bil n) := hessL ∘L (space n R α).subtypeL

@[simp] theorem value_apply (u : Solution n R α) (p : disk n R) : value u p = (u.val p).1 := rfl
@[simp] theorem grad_apply (u : Solution n R α) (p : disk n R) : grad u p = (u.val p).2.1 := rfl
@[simp] theorem hess_apply (u : Solution n R α) (p : disk n R) : hess u p = (u.val p).2.2 := rfl

theorem isJet_congr {u : H n R α (Fields n)} {v : H n R β (Fields n)}
    (h : ∀ p : disk n R, u p = v p) (hv : IsJet v) : IsJet u := by
  have h₀ : raw (valL u) = raw (valL v) := raw_congr fun p => by simp [h p]
  have h₁ : raw (gradL u) = raw (gradL v) := raw_congr fun p => by simp [h p]
  have h₂ : raw (hessL u) = raw (hessL v) := raw_congr fun p => by simp [h p]
  constructor
  · rw [h₀,h₁]; exact hv.first
  · rw [h₁,h₂]; exact hv.second
  · rw [h₀,h₁]; exact hv.robin

theorem jets_inclusion (h : β ≤ α) (u : Solution n R α) :
    HolderSpace.inclusionL h u.val ∈ space n R β :=
  isJet_congr (fun p => HolderSpace.inclusionL_apply h u.val p) (jet u)

def inclusion (h : β ≤ α) : Solution n R α →L[ℝ] Solution n R β :=
  (HolderSpace.inclusionL h ∘L (space n R α).subtypeL).codRestrict (space n R β) (jets_inclusion h)

@[simp] theorem inclusion_at (h : β ≤ α) (u : Solution n R α) (p : disk n R) :
    (inclusion h u).val p = u.val p := HolderSpace.inclusionL_apply h u.val p

theorem inclusion_compact (h : β < α) : IsCompactOperator (inclusion (n:=n) (R:=R) h.le) := by
  have hc := (HolderSpace.isCompactOperator_inclusionL (X:=disk n R) (Y:=Fields n) h).comp_clm
    (space n R α).subtypeL
  exact hc.codRestrict (jets_inclusion h.le) (space_closed _ _ _)

theorem eval_limit {ι : Type*} {l : Filter ι} {u : ι → Solution n R α} {v : Solution n R α}
    (hu : Tendsto u l (𝓝 v)) (p : disk n R) :
    Tendsto (fun i => (u i).val p) l (𝓝 (v.val p)) :=
  ((HolderSpace.evalCLM (α:=α) (Y:=Fields n) p).continuous.comp
    continuous_subtypeVal).continuousAt.tendsto.comp hu

theorem bounded_subsequence {u : ℕ → Solution n R α} {M : ℝ} (h : β < α)
    (hM : ∀ i, ‖u i‖ ≤ M) :
    ∃ z : Solution n R α, ∃ w : ℕ → ℕ, StrictMono w ∧
      Tendsto (fun j => inclusion h.le (u (w j))) atTop (𝓝 (inclusion h.le z)) := by
  have hc := (inclusion_compact (n:=n) (R:=R) h).isCompact_closure_image_closedBall M
  obtain ⟨v,_,w,hw,ht⟩ := hc.tendsto_subseq
    (x:=fun j => inclusion h.le (u j)) (fun j =>
      subset_closure (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hM j))))
  have he (p : disk n R) : Tendsto (fun i => (u (w i)).val p) atTop (𝓝 (v.val p)) :=
    eval_limit ht p
  have hh : HolderWith M.toNNReal α v.val := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ => ?_)
    apply le_of_tendsto ((he p).dist (he q))
    refine Eventually.of_forall fun i => ?_
    apply ((u (w i)).val.holderWith_nnnorm.dist_le _ _).trans
    exact mul_le_mul_of_nonneg_right ((hM (w i)).trans (Real.le_coe_toNNReal _)) (by positivity)
  let z : H n R α (Fields n) :=
    HolderSpace.ofBoundedContinuousFunction v.val.toBoundedContinuousFunction hh.memHolder
  have hz : z ∈ space n R α := isJet_congr (u:=z) (v:=v.val) (fun _ => rfl) (jet v)
  have heq : inclusion h.le (⟨z,hz⟩ : Solution n R α) = v :=
    Subtype.ext (HolderSpace.ext fun _ => rfl)
  exact ⟨⟨z,hz⟩,w,hw,by rw [heq]; exact ht⟩

end CapillaryLp.FullDisk
