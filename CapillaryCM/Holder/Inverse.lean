import CapillaryCM.Holder.Space

/-! # The inverse function theorem on the two Hölder spaces

For surjectivity, first solve the linear equation at order two. Schauder
regularity then places the solution in the domain of order m + 2.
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

variable {F : V → W} {L : V →L[ℝ] W} {P : V → Prop}
    {G : M.Carrier → N.Carrier} {B : M.Carrier →L[ℝ] N.Carrier}
    {z : space S U M}

theorem bijective (hr : RangeCondition R α)
    (L₀ : S →L[ℝ] T) (he : ∀ v, (L₀ v).val = L v.val) (hb : Function.Bijective L₀)
    (hh : ∀ v ∈ S, Regular R α m (raw (D (L v))) → Regular R α (m+2) (raw (U v)))
    (Q : space S U M →L[ℝ] space T D N)
    (hQ : ∀ v, (Q v).val.1 = L v.val.1) : Function.Bijective Q := by
  constructor
  · intro p q hpq
    have hl : L₀ ⟨_,p.property.1⟩ = L₀ ⟨_,q.property.1⟩ := by
      apply Subtype.ext
      rw [he,he]
      exact (hQ p).symm.trans ((congrArg (fun x : space T D N => x.val.1) hpq).trans (hQ q))
    exact Subtype.ext (first_injective hr.pos p.property q.property
      (congrArg Subtype.val (hb.1 hl)))
  intro q
  obtain ⟨a,ha⟩ := hb.2 ⟨q.val.1,q.property.1⟩
  have heq : L a.val = q.val.1 := (he a).symm.trans (congrArg Subtype.val ha)
  have hc : Regular R α m (raw (D (L a.val))) := by
    rw [heq]
    exact regular q.property
  obtain ⟨b,hb⟩ := exists_second hr.low M a.property (hh a.val a.property hc)
  let p : space S U M := ⟨(a.val,b),hb⟩
  exact ⟨p,Subtype.ext (first_injective hr.pos (Q p).property q.property
    ((hQ p).trans heq))⟩

theorem inverse [CompleteSpace V] [CompleteSpace W] (hr : RangeCondition R α)
    (hs : IsClosed (S : Set V)) (ht : IsClosed (T : Set W))
    (hf : HasStrictFDerivAt F L z.val.1) (hg : ContDiff ℝ ∞ G)
    (hp : ∀ᶠ v in 𝓝 z.val.1, P v) (hm : ∀ v ∈ S, F v ∈ T)
    (hh : ∀ p : V × M.Carrier, p ∈ space S U M → D (F p.1) = N.store (G p.2))
    (L₀ : S →L[ℝ] T) (he : ∀ v, (L₀ v).val = L v.val) (hb : Function.Bijective L₀)
    (hc : ∀ v ∈ S, Regular R α m (raw (D (L v))) → Regular R α (m+2) (raw (U v))) :
    FullDisk.InverseNear (space S U M) (space T D N) (Prod.map F G) (fun v => P v.1) z := by
  let _ : CompleteSpace (space S U M) := (closed hs).completeSpace_coe
  let _ : CompleteSpace (space T D N) := (closed ht).completeSpace_coe
  have hd := hf.prodMap z.val (hg.contDiffAt.hasStrictFDerivAt
    (hg.differentiable (by simp) _).hasFDerivAt (by simp))
  have hP : ∀ᶠ p : V × M.Carrier in 𝓝 z.val, P p.1 :=
    (continuous_fst.tendsto _).eventually hp
  have hF (p : V × M.Carrier) (h : p ∈ space S U M) :
      Prod.map F G p ∈ space T D N := ⟨hm _ h.1,hh p h⟩
  have hl := differential_mem (closed ht) (p:=z) hd
    (Eventually.of_forall fun p => hF _ p.property)
  let Q := (((L.prodMap (fderiv ℝ G z.val.2))).comp (space S U M).subtypeL).codRestrict
    (space T D N) hl
  exact FullDisk.subspace_inverse hd Q (fun _ => rfl)
    (bijective hr L₀ he hb hc Q (fun _ => rfl)) hP hF

end CapillaryCM.Holder
