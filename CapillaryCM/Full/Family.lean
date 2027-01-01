import CapillaryCM.Full.Isomorphism

/-! # Smooth families of right-hand sides in the full Hölder space

Adapted from CapillaryLp.DataBranch for data without symmetry.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → E n → ℝ} {S : Set X} {t : X}

theorem data_family (ha : α ≤ 1) (hf : ∀ t ∈ S, ∀ x ∈ disk n R,
      SmoothNear (Function.uncurry F) (t,x)) :
    ∃ G : X → Target n R α, (∀ t ∈ S, ContDiffAt ℝ ∞ G t) ∧
      ∀ t ∈ S, ∀ p : disk n R, (G t).val p = F t p := by
  obtain ⟨b,hb⟩ := pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id
  let T (t : X) : H n R α (X × E n) := HolderSpace.prodMkL (HolderSpace.constL t,b)
  have hc : ContDiff ℝ ∞ T :=
    HolderSpace.prodMkL.contDiff.comp (HolderSpace.constL.contDiff.prodMk contDiff_const)
  have ht (t : X) (p : disk n R) : T t p = (t,p.val) := by simp [T,hb]
  have hg (t : X) (h : t ∈ S) (p : disk n R) : SmoothNear (Function.uncurry F) (T t p) := by
    rw [ht]
    exact hf t h _ p.2
  refine ⟨fun t => project (post (Function.uncurry F) (T t)),fun t h =>
    project.contDiff.contDiffAt.comp t ((post_smooth (hg t h)).1.comp t hc.contDiffAt),?_⟩
  intro t h p
  apply project_eq
  intro q
  rw [(post_smooth (hg t h)).2.self_of_nhds q,ht]
  rfl

end CapillaryLp.FullDisk
