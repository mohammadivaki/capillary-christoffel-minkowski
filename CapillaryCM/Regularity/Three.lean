import CapillaryCM.Regularity.Radial

/-! # Three derivatives up to the boundary

The linear recovery identities use the disk calculus in CapillaryLp.ClosedResidue
and CapillaryLp.ClosedRecovery. Here the denominator comes from the nonlinear equation.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Regularity

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open TauCeti Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise
variable {B r s t : ℝ} {a b z : E n} {α β : ℝ≥0} {p : ℝ≥0∞}
    {L : DualMat n} {A : Mat n} {F : E n → DualMat n}

open DiskSpace
variable {c d m : E n → ℝ} {Φ : ℝ → E n → E n} {V : E n → E n}
    {ι : Type} {T : ι → ℝ}
variable {j : ℕ} {G : E n → Mat n}

theorem regular_coefficient (hr : RangeCondition R α) (hs : Regular R α j F) :
    Regular R α j (fun x => normalCoeff R x (F x)) := by
  have ht := regular_smooth (n:=n) (R:=R) (f:=fun x => trim R x ^ 2) hr.high.le
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) j
  have hp := regular_smooth (n:=n) (R:=R) (f:=spoke) hr.high.le
    (fun _ _ => (spoke_cd n).contDiffAt) j
  have hg := regular_smooth (n:=n) (R:=R) (f:=radialGap R) hr.high.le
    (fun _ _ => (radialGap_cd R n).contDiffAt) j
  exact (ht.mul (Regular.ap (X:=Mat n) (Y:=ℝ) hs
    (hp.linear (matOf n)) hr.low) hr.low).add hg

theorem recover_regular (hr : RangeCondition R α) (hu : C2 R u)
    (hh : Regular R α j (fun x => residue R x (D2 u x)))
    (h₀ : Regular R α j (fun x => D2 u x x x)) : Regular R α (j+2) u := by
  have h₁ := regular_smooth (n:=n) (R:=R) (f:=fun x => trim R x ^ 2) hr.high.le
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) j
  have h₂ := regular_smooth (n:=n) (R:=R) (f:=spoke) hr.high.le
    (fun _ _ => (spoke_cd n).contDiffAt) j
  have he := hh.add ((h₁.mul h₀ hr.low).smul h₂ hr.low)
  have hi := (stretch_reg hr n j).inv hr.low (fun x _ => (pow_pos (stretch_pos hr.pos x) 2).ne')
  apply Regular.of_hess hr.high.le hu
  refine (hi.smul he hr.low).congr ?_
  intro x _
  simp only
  rw [residue,sub_add_cancel,inv_smul_smul₀ (pow_pos (stretch_pos hr.pos x) 2).ne']

theorem regular_symbol (hr : RangeCondition R α) (hc : Regular R α j c)
    (hg : Regular R α j G) (k : ℕ) : Regular R α j (symbol k c G) := by
  have hh := (hg.prod hg).map (P:=fun p => secant k p.1 p.2) hr.low (secant_smooth k)
  exact (hc.smul hh hr.low).congr (fun _ _ => rfl)

theorem regular_remainder (hr : RangeCondition R α) (hc : Regular R α j c)
    (hd : Regular R α j d) (ht : Regular R α j (fun x => residue R x (D2 u x))) :
    Regular R α j (remainder R c d u) := by
  have hi := regular_smooth (n:=n) (R:=R) (f:=fun _ => (1:Mat n)) hr.high.le
    (fun _ _ => contDiffAt_const) j
  have hh := hc.div (stretch_reg hr n j) hr.low (fun x _ => (pow_pos (stretch_pos hr.pos x) 2).ne')
  exact (hh.smul (ht.linear (matOf n)) hr.low).add (hd.smul hi hr.low)

theorem Equation.radial (e : Equation R k c d m u) (hr : RangeCondition R α)
    (hc : Regular R α j c) (hd : Regular R α j d) (hm : Regular R α j m)
    (ht : Regular R α j (fun x => residue R x (D2 u x))) :
    Regular R α j (fun x => D2 u x x x) := by
  have hg := regular_remainder hr hc hd ht
  have he := regular_coefficient hr (regular_symbol hr hc hg k)
  have hi := regular_smooth (n:=n) (R:=R) (f:=id) hr.high.le (fun _ _ => contDiffAt_id) j
  have hp := ((stretch_reg hr n j).mul (hm.sub
    (hg.post (P:=fun H => md k H 1) hr.low (fun _ _ => md_cd contDiffAt_id contDiffAt_const k)))
      hr.low).add ((ht.ap hi hr.low).ap hi hr.low)
  refine (hp.div he hr.low (fun _ hx => (e.positive_coefficient hx).ne')).congr ?_
  intro x hx
  rw [div_eq_iff (e.positive_coefficient hx).ne',mul_comm (D2 u x x x)]
  exact (e.radial_eq hx).symm

theorem Equation.up (e : Equation R k c d m u) (hr : RangeCondition R α)
    (hc : Regular R α j c) (hd : Regular R α j d) (hm : Regular R α j m)
    (hf : Regular R α (j+1) u)
    (ht : ∀ a, Regular R α (j+1) (fun x => fderiv ℝ u x (dir R a x))) :
    Regular R α (j+2) u := by
  have hh := residue_reg hr e.reg hf ht
  exact recover_regular hr e.reg hh (e.radial hr hc hd hm hh)

theorem Equation.three (e : Equation R k c d m u) (hr : RangeCondition R α)
    (hc : Regular R α 1 c) (hd : Regular R α 1 d) (hm : Regular R α 1 m)
    (hf : Regular R α 2 u) : Regular R α 3 u :=
  e.up hr hc hd hm hf (e.direction hr hf hc hd hm)

end CapillaryCM.Regularity
