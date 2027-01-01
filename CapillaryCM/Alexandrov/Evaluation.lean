import CapillaryCM.Alexandrov.Poisson

/-! # The linear maps on the full Hölder spaces
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open CapillaryLp.FullDisk

variable {β : ℝ≥0}

abbrev Source (n : ℕ) (R : ℝ) (α : ℝ≥0) := FullDisk.Solution n R α
abbrev Data (n : ℕ) (R : ℝ) (α : ℝ≥0) := FullDisk.Target n R α
abbrev Low (n : ℕ) (R : ℝ) (α : ℝ≥0) := Source n R 0 →L[ℝ] Data n R α

theorem into_data (hα : 0 < α) (hf : Holds α f (disk n R)) :
    ∃ z : Data n R α, ∀ p : disk n R, z.val p = f p := by
  have hc := hf.cont hα
  obtain ⟨_,h⟩ := hf
  exact ⟨FullDisk.project (pack α hc h),fun _ => rfl⟩

theorem data_linear (F : disk n R → Source n R β →L[ℝ] ℝ)
    (hf : ∀ u, ∃ z : Data n R α, ∀ p : disk n R, z.val p = F p u) :
    ∃ T : Source n R β →L[ℝ] Data n R α, ∀ u, ∀ p : disk n R, (T u).val p = F p u := by
  choose D hD using hf
  let L : Source n R β →ₗ[ℝ] Data n R α := {
    toFun := D
    map_add' := by
      intro u v
      refine Subtype.ext (HolderSpace.ext fun p => ?_)
      change (D (u+v)).val p = (D u).val p + (D v).val p
      rw [hD,hD,hD,map_add]
    map_smul' := by
      intro c u
      refine Subtype.ext (HolderSpace.ext fun p => ?_)
      change (D (c • u)).val p = c • (D u).val p
      rw [hD,hD,map_smul] }
  have hc : Continuous L := by
    refine L.continuous_of_seq_closed_graph fun a u v ha hv => ?_
    refine Subtype.ext (HolderSpace.ext fun p => ?_)
    have ht : Tendsto (fun j => (D (a j)).val p) atTop (𝓝 (v.val p)) :=
      (((HolderSpace.evalCLM (α:=α) (Y:=ℝ) p).continuous.comp
        continuous_subtypeVal).tendsto _).comp hv
    change v.val p = (D u).val p
    simp_rw [hD] at ht ⊢
    exact tendsto_nhds_unique ht (((F p).continuous.tendsto _).comp ha)
  exact ⟨⟨L,hc⟩,hD⟩

def jetEval (α : ℝ≥0) (p : disk n R) : Source n R α →L[ℝ] Fields n :=
  HolderSpace.evalCLM p ∘L (FullDisk.space n R α).subtypeL

theorem jetEval_eq (hR : 0 < R) (u : Source n R α) (p : disk n R) :
    jetEval α p u = (FullDisk.lift u p,fderiv ℝ (FullDisk.lift u) p,D2 (FullDisk.lift u) p) :=
  FullDisk.jet_at hR u p

theorem Elliptic.order_two (h : Elliptic R A d) (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1) :
    ∃ T : FullDisk.Lin n R α, FullDisk.Represents T A 0 := by
  let F (p : disk n R) := (A p) ∘L matOf n ∘L ContinuousLinearMap.snd ℝ (Form n) (Bil n) ∘L
      ContinuousLinearMap.snd ℝ ℝ (Form n × Bil n) ∘L jetEval α p
  have he (u : Source n R α) (p : disk n R) :
      F p u = A p (Hess (FullDisk.lift u) p) := by
    change A p (matOf n (jetEval α p u).2.2) = _
    rw [jetEval_eq hR,matOf_Hess]
  have hi (u : Source n R α) : Holds α (Hess (FullDisk.lift u)) (disk n R) := by
    have hh : Holds α (raw (FullDisk.hess u)) (disk n R) := ⟨_,raw_holder _⟩
    refine (hh.clm (matOf n)).congr (fun x hx => ?_)
    exact (congrArg (matOf n) (FullDisk.second_in hR u hx).symm).trans (matOf_Hess _ _)
  have hh (u : Source n R α) : Holds α (fun x => A x (Hess (FullDisk.lift u) x)) (disk n R) :=
    (((h.principal ha).holder).prod (hi u)).comp (g:=fun p => p.1 p.2)
      hα (disk_compact _ _) (fun _ _ => contDiffAt_fst.clm_apply contDiffAt_snd)
  obtain ⟨T,hT⟩ := data_linear F (α:=α) (by
    intro u
    simp_rw [he]
    exact into_data hα (hh u))
  refine ⟨T,h.principal ha,holds_c1 ha (disk_compact _ _) (fun _ _ => contDiffAt_const),?_⟩
  intro u x hx
  rw [raw_apply _ hx,hT,he,Pi.zero_apply,zero_mul,sub_zero]

end CapillaryCM.Alexandrov
