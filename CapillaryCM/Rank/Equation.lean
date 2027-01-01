import CapillaryCM.Rank.Schur

/-! # The expansion at a lower test

The computations
are adapted from CapillaryLp.RankDifferential, RankExpansion and
RankCoefficient at exponent zero. In particular no division by the
unknown support function is needed.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

namespace BallEq

theorem expansion_eq (h : BallEq R k f u) (hx : x ∈ disk n R)
    (ht : LowerTest u ψ x a) {r t : ℝ} {z : E n} (hp : ψ x = r*t)
    (hz : gradient ψ x = r • z) :
    rankError k u ψ x a = r * expansion k u x a r t z := by
  let H := Hess u x
  let B := fderiv ℝ (Hess u) x a
  let O := omitted x a (ψ x) (gradient ψ x)
  let Q := DD (operator k) (x,H)
  have hc := h.reg _ hx
  have hb := D_Hess_symm hc a
  have he := DD_operator_x h.dim.le (h.psd hx).isHermitian (h.level _ hx) a a (hb.add hb)
  rw [act_add,ht.third_bound hc,ht.principal (cd3_to2 hc),symOuter_smul,correction,
    ht.principal (cd3_to2 hc),symOuter_smul] at he
  have hd : ContDiffAt ℝ 2 (operator k) (x,H) := recipSigma_cd (h.level _ hx)
  have h1 : Q (a,B) (a,B) - Q (0,B) (0,B) = Q (a,B+B) (a,0) := by
    rw [show Q = DD (operator k) (x,H) from rfl,dd_sub hd]
    simp
  have h2 : Q (0,B) (0,B) - Q (0,B-O) (0,B-O) = Q (0,B+B-O) (0,O) := by
    rw [show Q = DD (operator k) (x,H) from rfl,dd_sub hd]
    simp [← add_sub_assoc]
  have h3 : rankError k u ψ x a =
      Q (a,B+B) (0,ψ x • correction x (Hess w x) a) +
        fderiv ℝ (operator k) (x,H) (0,firstPart x a (ψ x) (gradient ψ x)) +
        Q (0,B+B-O) (0,O) := by
    change Q (a,B) (a,B) - Q (0,B-O) (0,B-O) = _
    rw [← sub_add_sub_cancel _ (Q (0,B) (0,B)),h1,h2]
    exact congrArg (· + Q (0,B+B-O) (0,O)) he
  have ho : O = r • omitted x a t z := by
    dsimp only [O]
    rw [hp,hz,omitted_smul]
  rw [h3,ho,hp,hz,firstPart_smul,← smul_smul r t,pair_scale _ r,pair_scale _ r,pair_scale _ r,
    map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_add,← mul_add]
  rfl

def testCoeff (k : ℕ) (u : E n → ℝ) (x a : E n) (r t : ℝ) (z : E n) :=
  (expansion k u x a r t z - lin k x (Hess u x) (productPart x a t z)) / D2 w x a a

theorem test_coeff (h : BallEq R k f u) (hx : ‖x‖ < R)
    (ht : LowerTest u ψ x a) {r t : ℝ} {z : E n} (hp : ψ x = r*t)
    (hz : gradient ψ x = r • z) :
    lin k x (Hess u x) (Hess ψ x) ≤ testCoeff k u x a r t z * r := by
  have he := h.test_ineq hx ht
  rw [h.expansion_eq (mem_disk.mpr hx.le) ht hp hz,Hess_productPart ht hp hz,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  rw [testCoeff,div_mul_eq_mul_div,le_div_iff₀ (D2_w_pos x ht.ne)]
  linarith only [he]

end BallEq

end CapillaryCM.FRT
