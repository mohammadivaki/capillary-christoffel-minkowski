import CapillaryCM.Regularity.Derivation

/-! # The differentiated equation in a tangential direction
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
variable {G : E n → Mat n}

theorem regular_curvature (hr : RangeCondition R α) (hc : Regular R α 1 c)
    (hd : Regular R α 1 d) (hu : C2 R u) (hf : Regular R α 3 u) :
    Regular R α 1 (curvature c d u) := by
  have hh := ((hf.hess hr.pos hu).linear (matOf n)).congr (f':=Hess u)
    (fun _ _ => matOf_Hess u _)
  have hi := regular_smooth (n:=n) (R:=R) (f:=fun _ => (1:Mat n)) hr.high.le
    (fun _ _ => contDiffAt_const) 1
  exact (hc.smul hh hr.low).add (hd.smul hi hr.low)

theorem Equation.part (e : Equation R k c d m u) (hr : RangeCondition R α)
    (hc : Regular R α 1 c) (hd : Regular R α 1 d) (hf : Regular R α 3 u) :
    PrincipalPart R α (symbol k c (curvature c d u)) := by
  have hg := regular_curvature hr hc hd e.reg hf
  refine ⟨(regular_symbol hr hc hg k).holds,
    fun x hx => (e.elliptic hx).smul (e.coeff x hx),?_⟩
  intro x hx D
  have hn := norm_ne_zero_iff.mp (hx.trans_ne e.pos.ne')
  have hm := curvature_mirror e.reg e.robin e.pos hx c d
  exact congrArg (fun z : ℝ => c x • z) (secant_mirror e.high hn hm hm D)

theorem field_identity (L : DualMat n) (Z : Bil n) (c p q : ℝ) (u v : E n → ℝ) (x : E n) :
    L (c • matOf n Z + p • Hess u x + q • (1:Mat n)) -
      p * L (Hess u x) - q * L 1 + c * L (matOf n (D2 v x - Z)) =
    c * L (Hess v x) := by
  rw [map_sub,map_sub,matOf_Hess]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem Equation.field (e : Equation R k c d m u) (hr : RangeCondition R α)
    (hc : C2 R c) (hd : C2 R d) (hm : C2 R m) (hu : C3 R u)
    (hC : Regular R α 2 c) (hD : Regular R α 2 d) (hM : Regular R α 2 m)
    (hf : Regular R α 3 u) (hV : Smooth R V) :
    Regular R α 1 (linearOp (symbol k c (curvature c d u)) (fun y => fderiv ℝ u y (V y))) := by
  have hg := regular_curvature hr hC.down hD.down e.reg hf
  have hl := (hg.prod hg).map (P:=fun p => secant k p.1 p.2) hr.low (secant_smooth k)
  have hv := regular_smooth hr.high.le hV 1
  have h₁ := (hM.grad (m:=0) hr.pos hm).ap hv hr.low
  have hh := ((hf.hess hr.pos e.reg).linear (matOf n)).congr (f':=Hess u)
    (fun _ _ => matOf_Hess u _)
  have h₂ := ((hC.grad (m:=0) hr.pos hc).ap hv hr.low).mul
    (Regular.ap (X:=Mat n) (Y:=ℝ) hl hh hr.low) hr.low
  have h₃ := ((hD.grad (m:=0) hr.pos hd).ap hv hr.low).mul
    (Regular.eval (X:=Mat n) (Y:=ℝ) hl 1) hr.low
  have h₄ := hC.down.mul (Regular.ap (X:=Mat n) (Y:=ℝ) hl
    ((comm_reg hr hV hu hf).linear (matOf n)) hr.low) hr.low
  refine (((h₁.sub h₂).sub h₃).add h₄).congr ?_
  intro x hx
  dsimp only
  rw [e.derivative hx hc hd hm hu]
  exact field_identity (secant k (curvature c d u x) (curvature c d u x))
    (D3 u x (V x)) _ _ _ u (fun y => fderiv ℝ u y (V y)) x

end CapillaryCM.Regularity
