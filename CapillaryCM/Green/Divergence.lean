import CapillaryCM.Green.Commutator
import CapillaryCM.Green.Cancel

/-! # The divergence-free Newton tensor

The covariant divergence vanishes by Codazzi. The two remaining terms in
the coordinate divergence come from the connection of the conformal metric.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Round

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}
open Matrix
open scoped Matrix.Norms.Elementwise

variable {H P D G : Mat n}

theorem outer_mul (x y b d : E n) : outer x y * outer b d = ⟪y,b⟫ • outer x d := by
  apply form_ext
  intro a c
  rw [left_outer,outer_form,form_smul,outer_form,real_inner_comm b y]
  ring

theorem outer_id (n : ℕ) : ∑ i : Fin n, outer (e i) (e i) = 1 := by
  refine Eq.trans ?_ (rows_sum (1:Mat n))
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : e i = rowVec 1 i := by
    ext j
    simp [e,rowVec,Matrix.one_apply,eq_comm]
  rw [← hi]

theorem outer_left (x y : E n) : ∑ i, ⟪x,e i⟫ • outer (e i) y = outer x y := by
  ext i j
  simp [Matrix.sum_apply,outer,vecMulVec_apply,e,Pi.single_apply,
    ite_mul,mul_ite]

theorem outer_right (x y : E n) : ∑ i, ⟪x,e i⟫ • outer y (e i) = outer y x := by
  ext i j
  simp [Matrix.sum_apply,outer,vecMulVec_apply,e,Pi.single_apply,
    mul_ite,mul_comm]

theorem spin_outer (x a d : E n) :
    commutator (frameSpin x a) (outer a d) =
      scale x • ((⟪a,a⟫ • outer x d - ⟪x,a⟫ • outer a d) -
        (⟪d,x⟫ • outer a a - ⟪d,a⟫ • outer a x)) := by
  simp only [commutator,frameSpin,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,
    Matrix.mul_sub,outer_mul,smul_sub]

theorem spin_contract (x d : E n) :
    ∑ i, commutator (frameSpin x (e i)) (outer (e i) d) =
      scale x • (((n:ℝ) • outer x d - outer x d) - (⟪d,x⟫ • (1:Mat n) - outer d x)) := by
  simp only [spin_outer,← Finset.smul_sum,Finset.sum_sub_distrib,
    real_inner_self_eq_norm_sq,norm_e,one_pow,one_smul,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,outer_left,outer_id,Nat.cast_smul_eq_nsmul]

theorem dNewton_div (hk : 1 ≤ k) (hkn : k ≤ n) (hu : ContDiffAt ℝ 3 u x) (d : E n) :
    ∑ i, dNewton k (tensorMat u x) (fderiv ℝ (tensorMat u) x (e i)) (outer (e i) d) =
      scale x * ((n:ℝ) * newton k (tensorMat u x) (outer x d) -
        ⟪x,d⟫ * newton k (tensorMat u x) 1) := by
  let T := tensorMat u x
  have hc := codazzi_cancel hk hkn T (fun i => covariant u x (e i))
    (fun _ _ b => codazzi hu _ b _) d
  have he (i : Fin n) : dNewton k T (covariant u x (e i)) (outer (e i) d) =
      dNewton k T (fderiv ℝ (tensorMat u) x (e i)) (outer (e i) d) -
      newton k T (commutator (frameSpin x (e i)) (outer (e i) d)) := by
    rw [covariant,map_add (dNewton k T)]
    change _ + dNewton k T (commutator (frameSpin x (e i)) T) (outer (e i) d) = _
    rw [eq_neg_of_add_eq_zero_left (dNewton_commutator hk hkn T (frameSpin x (e i)) (outer (e i) d))]
    rfl
  simp_rw [he] at hc
  rw [Finset.sum_sub_distrib,← map_sum,spin_contract,map_smul,map_sub,map_sub,map_sub,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,real_inner_comm x d,
    newton_outer (by omega) (tensorMat_symm (cd3_to2 hu)) k d x] at hc
  unfold T at hc
  linarith

end CapillaryCM.Round
