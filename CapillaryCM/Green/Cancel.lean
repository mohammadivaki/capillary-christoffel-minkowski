import CapillaryCM.Green.Slot

/-! # Cancellation of the covariant derivative by the Codazzi identity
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

theorem outer_sum_left (x y b : E n) : outer (x+y) b = outer x b + outer y b := by
  ext i j
  simp [outer,vecMulVec_apply,add_mul]

theorem outer_sum_right (x y b : E n) : outer b (x+y) = outer b x + outer b y := by
  ext i j
  simp [outer,vecMulVec_apply,mul_add]

theorem dNewton_row (hk : 1 ≤ k) (hkn : k ≤ n) (H : Mat n) (x y b : E n) :
    dNewton k H (outer x y) (outer x b) = 0 := by
  have hh := dNewton_parallel hk hkn H x (y+b)
  rw [outer_sum_right,map_add (dNewton k H)] at hh
  change dNewton k H (outer x y) (outer x y + outer x b) +
    dNewton k H (outer x b) (outer x y + outer x b) = 0 at hh
  rw [map_add,map_add,dNewton_parallel hk hkn,dNewton_parallel hk hkn,
    dNewton_symm hk hkn H (outer x b)] at hh
  linarith

theorem dNewton_alternating (hk : 1 ≤ k) (hkn : k ≤ n) (H : Mat n) (x y b d : E n) :
    dNewton k H (outer x y) (outer d b) = -dNewton k H (outer d y) (outer x b) := by
  have hh := dNewton_row hk hkn H (x+d) y b
  rw [outer_sum_left,outer_sum_left,map_add (dNewton k H)] at hh
  change dNewton k H (outer x y) (outer x b + outer d b) +
    dNewton k H (outer d y) (outer x b + outer d b) = 0 at hh
  rw [map_add,map_add,dNewton_row hk hkn,dNewton_row hk hkn,zero_add,add_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

def rowVec (H : Mat n) (i : Fin n) : E n := WithLp.toLp 2 (H i)

theorem rows_sum (H : Mat n) : ∑ i, outer (e i) (rowVec H i) = H := by
  ext i j
  simp [Matrix.sum_apply,outer,vecMulVec_apply,rowVec,e,Pi.single_apply,ite_mul]

theorem rows_eq (H : Mat n) (i : Fin n) (b : E n) :
    ⟪rowVec H i,b⟫ = form H b (e i) := by
  rw [← inner_act]
  simp [e,rowVec,act,mulVec,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]

theorem dual_sum (F : Fin n → Mat n →L[ℝ] ℝ) (H : Mat n) (s : Finset (Fin n)) :
    (∑ i ∈ s, F i) H = ∑ i ∈ s, F i H := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    rfl

theorem codazzi_cancel (hk : 1 ≤ k) (hkn : k ≤ n) (H : Mat n) (X : Fin n → Mat n)
    (hs : ∀ i j b, form (X i) b (e j) = form (X j) b (e i)) (d : E n) :
    ∑ i, dNewton k H (X i) (outer (e i) d) = 0 := by
  have hh (i j) : rowVec (X i) j = rowVec (X j) i := by
    apply ext_inner_right ℝ
    intro b
    rw [rows_eq,rows_eq,hs]
  let F (i j : Fin n) := dNewton k H (outer (e j) (rowVec (X i) j)) (outer (e i) d)
  have he (i) : dNewton k H (X i) (outer (e i) d) = ∑ j, F i j := by
    rw [← rows_sum (X i)]
    rw [map_sum]
    exact dual_sum _ _ _
  have hf (i j) : F i j = -F j i := by
    unfold F
    rw [hh i j,dNewton_alternating hk hkn]
  simp_rw [he]
  have ha : ∑ i, ∑ j, F i j = -∑ i, ∑ j, F i j := by
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2,i,2,j]; rw [hf]
    simp only [Finset.sum_neg_distrib]
  linarith

end CapillaryCM.Round
