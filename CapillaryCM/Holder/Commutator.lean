import CapillaryCM.Regularity.Linear

/-! # Tangential differentiation of the linearized equation

We adapt CapillaryLp.ClosedCommutator to coefficients of class C^{m+1,α}
and differentiate once in a smooth direction V.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

variable {V : E n → E n}

theorem comm_reg (hr : RangeCondition R α) (hV : Smooth R V)
    (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x) (hf : Regular R α (m+2) u) :
    Regular R α m (fun x => D2 (fun y => fderiv ℝ u y (V y)) x - D3 u x (V x)) := by
  have hc : C2 R u := fun _ hx => cd3_to2 (hu _ hx)
  have hg := (hf.grad hr.pos hc).down
  have hh := hf.hess hr.pos hc
  apply Regular.clm hr.high.le
  intro a
  apply Regular.clm hr.high.le
  intro b
  have ha := regular_smooth hr.high.le (smooth_d hV) m
  have hb := regular_smooth hr.high.le (smooth_d (smooth_d hV)) m
  refine ((((hh.eval a).ap (ha.eval b) hr.low).add ((hh.eval b).ap (ha.eval a) hr.low)).add
    (hg.ap ((hb.eval a).eval b) hr.low)).congr ?_
  intro x hx
  change _ = D2 (fun y => fderiv ℝ u y (V y)) x a b - D3 u x (V x) a b
  rw [D2_field (hu _ hx) ((hV _ hx).of_le (by simp)),add_sub_cancel_left]

theorem trace_reg (hr : RangeCondition R α) (hs : Regular R α (m+1) A)
    (hd : ∀ x ∈ disk n R, DifferentiableAt ℝ A x) (hV : Smooth R V)
    (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x) (hf : Regular R α (m+2) u)
    (hg : Regular R α (m+1) (linearOp A u)) :
    Regular R α m (linearOp A (fun x => fderiv ℝ u x (V x))) := by
  have hc : C2 R u := fun _ hx => cd3_to2 (hu _ hx)
  have hh (x) (hx : x ∈ disk n R) := (cd3_Hess (hu x hx)).differentiableAt (by simp)
  have h₁ := (hg.diff hr.pos (fun x hx => (hd x hx).clm_apply (hh x hx))).ap
    (regular_smooth hr.high.le hV m) hr.low
  have h₂ := Regular.ap (X:=Mat n) (Y:=ℝ) ((hs.diff hr.pos hd).ap (regular_smooth hr.high.le hV m) hr.low)
    (((hf.hess hr.pos hc).linear (matOf n)).congr (f':=Hess u) (fun _ _ => matOf_Hess u _)) hr.low
  have h₃ := Regular.ap (X:=Mat n) (Y:=ℝ) hs.down
    ((comm_reg hr hV hu hf).linear (matOf n)) hr.low
  refine ((h₁.sub h₂).add h₃).congr ?_
  intro x hx
  simp only [linearOp]
  have he : fderiv ℝ (linearOp A u) x (V x) =
      A x (matOf n (D3 u x (V x))) + (fderiv ℝ A x (V x)) (Hess u x) := by
    refine (congrArg (fun L : E n →L[ℝ] ℝ => L (V x)) (fderiv_clm_apply (hd x hx) (hh x hx))).trans ?_
    exact congrArg (fun M => A x M + (fderiv ℝ A x (V x)) (Hess u x)) (D_Hess (hu _ hx) (V x))
  rw [he]
  have aux (L : DualMat n) (Z : Bil n) (w : E n → ℝ) (r : ℝ) :
      L (matOf n Z) + r - r + L (matOf n (D2 w x - Z)) = L (Hess w x) := by
    rw [map_sub,map_sub,matOf_Hess]
    ring
  exact aux (A x) (D3 u x (V x)) _ (fderiv ℝ A x (V x) (Hess u x))

end CapillaryCM.Holder
