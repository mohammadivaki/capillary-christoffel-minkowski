import CapillaryCM.Holder.Commutator

/-! # Linear Schauder regularity at every finite order

We differentiate along the vector fields preserving the Robin condition
and solve for the second radial derivative as in CapillaryLp.ClosedRecovery.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

theorem radial (hr : RangeCondition R α) (ha : PrincipalPart R α A)
    (hs : Regular R α m A) (ht : Regular R α m (fun x => residue R x (D2 u x)))
    (hg : Regular R α m (linearOp A u)) : Regular R α m (fun x => D2 u x x x) := by
  have hh := Regular.ap (X:=Mat n) (Y:=ℝ) hs
    (ht.linear (matOf n)) hr.low
  have hi := regular_smooth (n:=n) (R:=R) (f:=id) hr.high.le (fun _ _ => contDiffAt_id) m
  have hc := (((stretch_reg hr n m).mul hg hr.low).sub hh).add ((ht.ap hi hr.low).ap hi hr.low)
  have he (x) (hx : x ∈ disk n R) := (normalCoeff_pos hr.pos hx (ha.pos x hx)).ne'
  refine (hc.div (Regularity.regular_coefficient hr hs) hr.low he).congr ?_
  intro x hx
  simp only [id_eq]
  rw [div_eq_iff (he x hx),mul_comm (D2 u x x x),normalCoeff_mul,matOf_Hess]
  rfl

theorem direction (hr : RangeCondition R α) (ha : PrincipalPart R α A)
    (hs : Regular R α m A) (hu : C2 R u) (hf : Regular R α (m+1) u)
    (ht : ∀ a, Regular R α (m+1) (fun x => fderiv ℝ u x (dir R a x)))
    (hg : Regular R α m (linearOp A u)) : Regular R α (m+2) u := by
  have hh := residue_reg hr hu hf ht
  exact Regularity.recover_regular hr hu hh (radial hr ha hs hh hg)

theorem principal_congr {F : E n → DualMat n} (ha : PrincipalPart R α A)
    (he : EqOn F A (disk n R)) : PrincipalPart R α F := by
  refine ⟨?_,fun x hx b hb => (he hx).symm ▸ ha.pos _ hx b hb,?_⟩
  · exact ha.holder.congr he.symm
  intro x hx M
  rw [he (mem_disk.mpr hx.le),ha.rim _ hx]

theorem linear_regular (hr : RangeCondition R α) (hn : 0 < n) (ha : PrincipalPart R α A)
    (hs : Regular R α m A) (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α m (linearOp A u)) : Regular R α (m+2) u := by
  induction m generalizing A u with
  | zero => exact hf
  | succ m ih =>
    have hh := ih ha hs.down hu hb hf hg.down
    cases m with
    | zero => exact Regularity.linear_three hr hn ha hs hu hb hf hg
    | succ j =>
      obtain ⟨v,hv,he,hv'⟩ := hh.extension hr.pos hr.low
      have hv₃ : ∀ x ∈ disk n R, ContDiffAt ℝ 3 v x :=
        fun x _ => hv.contDiffAt.of_le (by exact_mod_cast (show 3 ≤ j + 1 + 2 by omega))
      have hv₂ : C2 R v := fun _ hx => cd3_to2 (hv₃ _ hx)
      have hr' : Robin R v := by
        intro x hx
        have hm := mem_disk.mpr hx.le
        rw [disk_deriv_eq hr.pos hm (hv₂.diff hm) (hu.diff hm) he,he hm,hb x hx]
      obtain ⟨F,hF,hF',hs'⟩ := @Regular.extension n R α (DualMat n) _ _ A _
        (inferInstanceAs (CompleteSpace (DualMat n))) hs hr.pos hr.low
      have ha' := principal_congr ha hF'
      have hd : ∀ x ∈ disk n R, DifferentiableAt ℝ F x :=
        fun x _ => hF.contDiffAt.differentiableAt (by simp)
      have hg' : Regular R α (j+2) (linearOp F v) := by
        refine hg.congr fun x hx => ?_
        rw [linearOp,linearOp,hF' hx,disk_Hess_eq hr.pos hv₂ hu he hx]
      apply Regular.congr _ he
      refine direction hr ha' hs' hv₂ hv' (fun a => ?_) hg'
      have ht := dir_tangent R a
      have hc : C2 R (fun x => fderiv ℝ v x (dir R a x)) :=
        fun x hx => ((hv₃ x hx).fderiv_right (m:=2) (by norm_num)).clm_apply
          ((ht.reg _ hx).of_le (by simp))
      have hv₀ := (hv'.grad hr.pos hv₂).ap (regular_smooth hr.high.le ht.reg (j+2)) hr.low
      exact ih ha' hs'.down hc (ht.robin hr.pos hv₂ hr') (hv₀.of_le (by omega))
        (trace_reg hr hs' hd ht.reg hv₃ hv' hg')

end CapillaryCM.Holder
