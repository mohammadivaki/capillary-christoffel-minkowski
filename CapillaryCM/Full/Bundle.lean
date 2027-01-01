import CapillaryCM.Full.Space
import CapillaryLp.JetBound

/-! # Robin jets and Kelvin extension

Adapted from the Kelvin, Bundle and JetBound proofs in CapillaryLp for the full
Robin space, including the horizontal translation modes.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

theorem solution_jet (v : Solution n R α) :
    JetOn R (raw (value v)) (raw (grad v)) (raw (hess v)) :=
  ⟨(jet v).first,(jet v).second,raw_cont _,(jet v).robin⟩

def lift : Solution n R α →ₗ[ℝ] (E n → ℝ) where
  toFun v := kelvin R (raw (value v))
  map_add' v w := by simp [raw_add,kelvin_add]
  map_smul' t v := by simp [raw_smul,kelvin_smul]

theorem lift_cd (hR : 0 < R) (v : Solution n R α) : ContDiff ℝ 2 (lift v) :=
  (solution_jet v).kelvin_cd hR

theorem lift_c2 (hR : 0 < R) (v : Solution n R α) : C2 R (lift v) :=
  fun _ _ => (lift_cd hR v).contDiffAt

theorem lift_in (v : Solution n R α) : EqOn (lift v) (raw (value v)) (disk n R) := kelvin_in

theorem first_in (hR : 0 < R) (v : Solution n R α) :
    EqOn (fderiv ℝ (lift v)) (raw (grad v)) (disk n R) := by
  change EqOn (fderiv ℝ (kelvin R _)) _ _
  rw [(solution_jet v).d_kelvin hR]
  exact glue_in

theorem second_in (hR : 0 < R) (v : Solution n R α) :
    EqOn (D2 (lift v)) (raw (hess v)) (disk n R) := by
  change EqOn (D2 (kelvin R _)) _ _
  rw [(solution_jet v).d2_kelvin hR]
  exact glue_in

theorem lift_robin (hR : 0 < R) (v : Solution n R α) : Robin R (lift v) := by
  intro x hx
  rw [lift_in v (mem_disk.mpr hx.le),first_in hR v (mem_disk.mpr hx.le)]
  exact (jet v).robin x hx

theorem jet_at (hR : 0 < R) (v : Solution n R α) (p : disk n R) :
    v.val p = (lift v p, fderiv ℝ (lift v) p, D2 (lift v) p) := by
  rw [lift_in v p.2,first_in hR v p.2,second_in hR v p.2,raw_coe,raw_coe,raw_coe]
  rfl

theorem solution_ext (hR : 0 < R) {v w : Solution n R α}
    (h : EqOn (lift v) (lift w) (disk n R)) : v = w := by
  have hd : EqOn (fderiv ℝ (lift v)) (fderiv ℝ (lift w)) (disk n R) :=
    fun _ hx => disk_deriv_eq hR hx ((lift_c2 hR v).diff hx) ((lift_c2 hR w).diff hx) h
  have hb : EqOn (D2 (lift v)) (D2 (lift w)) (disk n R) :=
    fun _ hx => disk_deriv_eq hR hx ((lift_c2 hR v).diffD hx) ((lift_c2 hR w).diffD hx) hd
  refine Subtype.ext (HolderSpace.ext fun p => ?_)
  rw [jet_at hR,jet_at hR,h p.2,hd p.2,hb p.2]

variable {C : ℝ≥0} {u : E n → ℝ}

theorem isJet_of_fields {v : H n R α (Fields n)}
    (hu : C2 R u) (hr : Robin R u)
    (hv : ∀ p : disk n R, v p = (u p,fderiv ℝ u p,D2 u p)) : IsJet v := by
  have h₀ : EqOn (raw (valL v)) u (disk n R) :=
    fun x hx => by rw [raw_apply _ hx,valL_apply,hv]
  have h₁ : EqOn (raw (gradL v)) (fderiv ℝ u) (disk n R) :=
    fun x hx => by rw [raw_apply _ hx,gradL_apply,hv]
  have h₂ : EqOn (raw (hessL v)) (D2 u) (disk n R) :=
    fun x hx => by rw [raw_apply _ hx,hessL_apply,hv]
  constructor
  · intro x hx
    rw [h₁ hx]
    exact (hu.diff hx).hasFDerivAt.hasFDerivWithinAt.congr h₀ (h₀ hx)
  · intro x hx
    rw [h₂ hx]
    exact (hu.diffD hx).hasFDerivAt.hasFDerivWithinAt.congr h₁ (h₁ hx)
  · intro x hx
    rw [h₀ (mem_disk.mpr hx.le),h₁ (mem_disk.mpr hx.le),hr x hx]

theorem bundle (hα : α ≤ 1) (hu : C2 R u) (hr : Robin R u)
    (hb : HolderOnWith C α (D2 u) (disk n R)) :
    ∃ v : Solution n R α, EqOn (lift v) u (disk n R) := by
  obtain ⟨f,hf⟩ := pack_c1 hα (f:=u) (R:=R) fun x hx =>
    ((hu x hx).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffWithinAt
  obtain ⟨g,hg⟩ := pack_c1 hα (f:=fderiv ℝ u) (R:=R) fun x hx =>
    ((hu x hx).fderiv_right (m:=1) (by norm_num)).contDiffWithinAt
  let b := pack α (of_c2 hu hr).cont hb
  let w := HolderSpace.prodMkL (f,HolderSpace.prodMkL (g,b))
  have hw : w ∈ space n R α := isJet_of_fields hu hr fun p => by simp [w,hf,hg,b]
  refine ⟨⟨w,hw⟩,fun x hx => ?_⟩
  rw [lift_in _ hx,raw_apply _ hx]
  simp [w,hf]

theorem bundle_c3 (hα : α ≤ 1) (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x)
    (hr : Robin R u) :
    ∃ v : Solution n R α, EqOn (lift v) u (disk n R) := by
  have hb : ContDiffOn ℝ 1 (D2 u) (disk n R) :=
    fun _ hx => (cd3_D2 (hu _ hx)).contDiffWithinAt
  obtain ⟨_,h⟩ := hb.exists_holderOnWith (disk_convex n R) (disk_compact n R) hα
  exact bundle hα (fun _ hx => cd3_to2 (hu _ hx)) hr h

variable {M K : ℝ≥0} {v : Solution n R α}

@[simp] theorem lift_inclusion (h : β ≤ α) (v : Solution n R α) :
    lift (inclusion h v) = lift v :=
  congrArg (kelvin R) (raw_congr (u:=value (inclusion h v)) (v:=value v) fun p => by simp)

theorem jet_bound (hR : 0 < R) (h : β ≤ α) (hv : ‖inclusion h v‖ ≤ M) :
    JetBound R M (lift v) := by
  have he (x : E n) (hx : x ∈ disk n R) := ((inclusion h v).val.norm_apply_le ⟨x,hx⟩).trans hv
  have hb (x : E n) (hx : x ∈ disk n R) :
      ‖lift v x‖ ≤ M ∧ ‖fderiv ℝ (lift v) x‖ ≤ M ∧ ‖D2 (lift v) x‖ ≤ M := by
    simpa only [jet_at hR,lift_inclusion,Prod.norm_def,max_le_iff] using he x hx
  exact ⟨fun _ hx => (hb _ hx).1,fun _ hx => (hb _ hx).2.1,fun _ hx => (hb _ hx).2.2⟩

theorem jet_norm (hR : 0 < R) (ha : α ≤ 1)
    (h : JetBound R M (lift v)) (hb : HolderOnWith K α (D2 (lift v)) (disk n R)) :
    ‖v‖ ≤ (M:ℝ) + (max (M+2*M) (max (M+2*M) K) : ℝ≥0) := by
  have hu := lift_c2 hR v
  have hw := (h.val_holder hu ha).prodMk ((h.first_holder hu ha).prodMk hb)
  refine HolderSpace.norm_le_of_norm_le_of_holderWith (f:=v.val) M.coe_nonneg ?_ ?_
  · intro p
    rw [jet_at hR,Prod.norm_def,Prod.norm_def]
    exact max_le (h.val _ p.2) (max_le (h.first _ p.2) (h.second _ p.2))
  · have he : (v.val : disk n R → Fields n) =
        (disk n R).domRestrict (fun x => (lift v x, fderiv ℝ (lift v) x, D2 (lift v) x)) :=
      funext (jet_at hR v)
    rw [he]
    exact hw.holderWith

end CapillaryLp.FullDisk
