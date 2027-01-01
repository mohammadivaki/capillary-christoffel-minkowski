import CapillaryCM.Holder.Space
import CapillaryLp.DataBranch

/-! # Continuity of the data in the Hölder norm of order m

The first step is the superposition argument in CapillaryLp.DataBranch.
We apply the same argument to each spatial derivative.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → E n → Y} {S : Set X} {t : X}

open HolderModel

theorem family_zero (ha : α ≤ 1) (hf : ∀ t ∈ S, ∀ x ∈ disk n R,
      SmoothNear (Function.uncurry F) (t,x)) :
    ∃ G : X → H n R α Y, ContinuousOn G S ∧
      ∀ t ∈ S, EqOn (raw (G t)) (F t) (disk n R) := by
  obtain ⟨b,hb⟩ := pack_c1 (R:=R) (n:=n) ha (f:=id) contDiffOn_id
  let T (t : X) : H n R α (X × E n) := HolderSpace.prodMkL (HolderSpace.constL t,b)
  have hc : ContDiff ℝ ∞ T :=
    HolderSpace.prodMkL.contDiff.comp (HolderSpace.constL.contDiff.prodMk contDiff_const)
  have ht (t : X) (p : disk n R) : T t p = (t,p.val) := by simp [T,hb]
  have hg (t : X) (h : t ∈ S) (p : disk n R) : SmoothNear (Function.uncurry F) (T t p) := by
    rw [ht]
    exact hf t h _ p.2
  refine ⟨fun t => post (Function.uncurry F) (T t),fun t h =>
    ((post_smooth (hg t h)).1.comp t hc.contDiffAt).continuousAt.continuousWithinAt,?_⟩
  intro t h x hx
  rw [raw_apply _ hx,(post_smooth (hg t h)).2.self_of_nhds _,ht]
  rfl

def spatial (F : X → E n → Y) (t : X) (x : E n) : E n →L[ℝ] Y :=
  fderiv ℝ (Function.uncurry F) (t,x) ∘L ContinuousLinearMap.inr ℝ X (E n)

omit [FiniteDimensional ℝ X] in
theorem spatial_near (h : SmoothNear (Function.uncurry F) (t,x)) :
    SmoothNear (Function.uncurry (spatial F)) (t,x) := by
  filter_upwards [h] with p hp
  exact (hp.fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const

omit [FiniteDimensional ℝ X] in
theorem spatial_derivative (h : SmoothNear (Function.uncurry F) (t,x)) :
    HasFDerivAt (F t) (spatial F t x) x :=
  (h.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (f:=fun a => (t,a)) x
    ((hasFDerivAt_const (𝕜:=ℝ) t x).prodMk (hasFDerivAt_id _))

theorem family [CompleteSpace Y] (ha : α ≤ 1) (hf : ∀ t ∈ S, ∀ x ∈ disk n R,
      SmoothNear (Function.uncurry F) (t,x)) (m : ℕ) :
    ∃ G : X → (build n R α m Y).Carrier, ContinuousOn G S ∧
      ∀ t ∈ S, EqOn (raw ((build n R α m Y).store (G t))) (F t) (disk n R) := by
  classical
  induction m generalizing Y with
  | zero => exact family_zero ha hf
  | succ m ih =>
    let N := build n R α m (E n →L[ℝ] Y)
    obtain ⟨G,hG,hg⟩ := family_zero ha hf
    obtain ⟨D,hD,hd⟩ := ih (F:=spatial F) (fun t ht x hx => spatial_near (hf _ ht _ hx))
    have hm (t : X) (ht : t ∈ S) : (G t,D t) ∈ N.compatible := by
      intro x hx
      change HasFDerivWithinAt (raw (G t)) (raw (N.store (D t)) x) _ _
      rw [show raw (N.store (D t)) x = spatial F t x from hd t ht hx]
      exact (spatial_derivative (hf _ ht _ hx)).hasFDerivWithinAt.congr (hg t ht) (hg t ht hx)
    let T : X → N.compatible := fun t => if h : t ∈ S then ⟨_,hm t h⟩ else 0
    have he (t : X) (ht : t ∈ S) : (T t).val = (G t,D t) := by simp only [T,dite_eq_left ht]
    have hc : ContinuousOn T S := by
      apply IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (hG.prodMk hD).congr (fun t ht => he t ht)
    refine ⟨T,hc,fun t ht => ?_⟩
    change EqOn (raw (T t).val.1) _ _
    rw [he t ht]
    exact hg t ht

end CapillaryCM.Holder
