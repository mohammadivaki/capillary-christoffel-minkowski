import CapillaryCM.Holder.Inverse

/-! # Local inversion of the elementary symmetric function

In the affine chart we multiply the prescribed function by the fixed factor
det D²w / (n choose k). The derivative acts by k times the mixed variation.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

variable {V W X Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Submodule ℝ V} {T : Submodule ℝ W}
    {U : V →L[ℝ] H n R α ℝ} {D : W →L[ℝ] H n R α ℝ}
    {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}

variable {F : V → W} {L : V →L[ℝ] W} {P : V → Prop} {Z : V → E n → ℝ}
    {z : space S U M}

structure RobinSpace (R : ℝ) (α : ℝ≥0) (U : V →L[ℝ] H n R α ℝ)
    (Z : V → E n → ℝ) : Prop where
  represents : ∀ v, EqOn (Z v) (raw (U v)) (disk n R)
  c2 : ∀ v, C2 R (Z v)
  robin : ∀ v, Robin R (Z v)
  reg : ∀ v, Regular R α 2 (Z v)

theorem RobinSpace.lift (h : RobinSpace R α U Z)
    {p : V × M.Carrier} (hp : p ∈ space S U M) :
    EqOn (raw (M.store p.2)) (Z p.1) (disk n R) := by
  rw [← hp.2]
  exact (h.represents _).symm

theorem RobinSpace.inverse [CompleteSpace V] [CompleteSpace W] (h : RobinSpace R α U Z)
    (N : HolderModel n R α m ℝ) (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : IsClosed (S : Set V)) (ht : IsClosed (T : Set W))
    (hu : Cap R (Z z.val.1)) (hw : Cap R w₀) (hw' : Regular R α (m+2) w₀)
    (hf : HasStrictFDerivAt F L z.val.1)
    (hp : ∀ᶠ v in 𝓝 z.val.1, P v) (hm : ∀ v ∈ S, F v ∈ T)
    (hh : ∀ v, ∀ p : disk n R, D (F v) p = mixedHess k (Z v) w₀ p)
    (hl : ∀ v, ∀ p : disk n R,
      D (L v) p = (k:ℝ) * mixedVariation k (Z z.val.1) w₀ (Z v) p)
    (L₀ : S →L[ℝ] T) (he : ∀ v, (L₀ v).val = L v.val) (hb : Function.Bijective L₀) :
    ∃ G : M.Carrier → N.Carrier, ContDiff ℝ ∞ G ∧
      (∀ a, ∀ p : disk n R, eval N p (G a) = md k (hessian M a p) (Hess w₀ p)) ∧
      FullDisk.InverseNear (space S U M) (space T D N) (Prod.map F G) (fun v => P v.1) z := by
  obtain ⟨G,hG,hg⟩ := Field.mixed M N hr hw.reg hw' k
  refine ⟨G,hG,hg,Holder.inverse hr hs ht hf hG hp hm ?_ L₀ he hb ?_⟩
  · intro p h₁
    apply HolderSpace.ext
    intro x
    have hg' := hg p.2 x
    dsimp only at hg'
    rw [hessian_eq hr.pos p.2 (h.lift h₁) (h.c2 p.1) x.2] at hg'
    exact (hh _ x).trans hg'.symm
  intro v _ hv
  have hc := (regular z.property).congr (h.represents _).symm
  refine (variation_regular hr hk hkn hu hw hc hw' (h.c2 v) (h.robin v) (h.reg v)
    hv ?_).congr (h.represents _)
  intro x hx
  exact (raw_apply _ hx).trans (hl v ⟨x,hx⟩)

end CapillaryCM.Holder
