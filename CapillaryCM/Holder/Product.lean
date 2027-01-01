import CapillaryLp.HolderProduct

/-! # Hölder spaces of arbitrary order without a symmetry assumption

We adapt CapillaryLp.HolderProduct to the full space in §5.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type}
    {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}
    {F G : X → E n → ℝ}

def eval (N : HolderModel n R α m ℝ) (p : disk n R) : N.Carrier →L[ℝ] ℝ :=
  HolderSpace.evalCLM p ∘L N.store

theorem eval_eq (p : disk n R) (z : N.Carrier) : eval N p z = raw (N.store z) p := by
  simp [eval]

theorem ext (hR : 0 < R) {v w : N.Carrier}
    (h : ∀ p : disk n R, eval N p v = eval N p w) : v = w :=
  N.inj hR (HolderSpace.ext h)

theorem bilinear (N : HolderModel n R α m ℝ) (hr : RangeCondition R α) :
    ∃ B : N.Carrier →L[ℝ] N.Carrier →L[ℝ] N.Carrier, ∀ f g p,
      eval N p (B f g) = eval N p f * eval N p g := by
  let P (p : disk n R) := (eval N p).smulRight (eval N p)
  have he (f g : N.Carrier) (p : disk n R) : P p f g = eval N p f * eval N p g := rfl
  have hx (f g : N.Carrier) : ∃! v, ∀ p : disk n R, P p f g = eval N p v := by
    have hc := (N.reg f).mul (N.reg g) hr.low
    obtain ⟨v,hv⟩ := N.represent hr.low _ hc
    have h (p : disk n R) : P p f g = eval N p v := by
      rw [he,eval_eq,eval_eq,eval_eq,hv p.2]
    exact ⟨v,h,fun u hu => ext hr.pos fun p => (hu p).symm.trans (h p)⟩
  obtain ⟨B,hB⟩ := relation_bilinear P (eval N) hx
  exact ⟨B,fun f g p => (hB f g p).symm⟩

def Field (N : HolderModel n R α m ℝ) (F : X → E n → ℝ) : Prop :=
  ∃ G : X → N.Carrier, ContDiff ℝ ∞ G ∧ ∀ z, ∀ p : disk n R, eval N p (G z) = F z p

namespace Field

theorem mul (h : Field N F) (h' : Field N G) (hr : RangeCondition R α) :
    Field N (fun z x => F z x * G z x) := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨B,hB,hg⟩ := h'
  obtain ⟨L,hL⟩ := bilinear N hr
  exact ⟨_,(L.contDiff.comp hA).clm_apply hB,fun z p =>
    (hL _ _ p).trans (congrArg₂ (· * ·) (hf z p) (hg z p))⟩

theorem add (h : Field N F) (h' : Field N G) :
    Field N (fun z x => F z x + G z x) := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨B,hB,hg⟩ := h'
  refine ⟨A+B,hA.add hB,fun z p => ?_⟩
  rw [Pi.add_apply,map_add,hf,hg]

theorem fixed (hr : RangeCondition R α) (hu : Regular R α m u) :
    Field N (fun _ : X => u) := by
  obtain ⟨v,hv⟩ := N.represent hr.low _ hu
  exact ⟨fun _ => v,contDiff_const,fun _ p => (eval_eq p v).trans (hv p.2)⟩

theorem const (hr : RangeCondition R α) (c : ℝ) :
    Field N (fun _ : X => fun _ => c) :=
  fixed hr (regular_smooth hr.high.le (fun _ _ => contDiffAt_const) _)

theorem sum (hr : RangeCondition R α) {T : ι → X → E n → ℝ}
    (s : Finset ι) (ht : ∀ i, Field N (T i)) :
    Field N (fun z x => ∑ i ∈ s, T i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (N:=N) (X:=X) hr 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (ht i).add ih

theorem prod (hr : RangeCondition R α) {T : ι → X → E n → ℝ}
    (s : Finset ι) (ht : ∀ i, Field N (T i)) :
    Field N (fun z x => ∏ i ∈ s, T i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (N:=N) (X:=X) hr 1
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (ht i).mul ih hr

end Field

end CapillaryCM.Holder
