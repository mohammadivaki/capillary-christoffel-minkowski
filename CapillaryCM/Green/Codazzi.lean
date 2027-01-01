import CapillaryCM.Rank.Derivative

/-! # The Codazzi identity in a stereographic orthonormal frame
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

def commutator (G H : Mat n) := G * H - H * G

def frameSpin (x a : E n) := scale x • (outer x a - outer a x)

def covariant (u : E n → ℝ) (x a : E n) : Mat n :=
  fderiv ℝ (tensorMat u) x a + commutator (frameSpin x a) (tensorMat u x)

theorem left_outer (x a : E n) (H : Mat n) (b c : E n) :
    form (outer x a * H) b c = form H b a * ⟪x,c⟫ := by
  rw [← inner_act,act_mul,act_outer,real_inner_smul_left,real_inner_comm (act H b) a,inner_act]

theorem right_outer (H : Mat n) (x a b c : E n) :
    form (H * outer x a) b c = ⟪a,b⟫ * form H x c := by
  rw [← inner_act,act_mul,act_outer]
  have hh (t : ℝ) : act H (t • x) = t • act H x := by simp [act,mulVec_smul]
  rw [hh,real_inner_smul_left,inner_act]

theorem spin_tensor (x a : E n) (u : E n → ℝ) :
    commutator (frameSpin x a) (tensorMat u x) =
      commutator (outer x a - outer a x) (Hess u x) := by
  simp only [commutator,frameSpin,tensorMat,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_add,smul_smul]
  simp only [mul_inv_cancel₀ (scale_pos x).ne',inv_mul_cancel₀ (scale_pos x).ne',one_smul,
    mul_comm (height u x) (scale x)]
  abel

theorem covariant_form (hu : ContDiffAt ℝ 3 u x) (a b c : E n) :
    form (covariant u x a) b c =
      (scale x)⁻¹ * D3 u x a b c +
      ⟪x,a⟫ * D2 u x b c + ⟪x,b⟫ * D2 u x a c + ⟪x,c⟫ * D2 u x a b -
      (D2 u x a x * ⟪b,c⟫ + D2 u x b x * ⟪a,c⟫ + D2 u x c x * ⟪a,b⟫) := by
  rw [covariant,spin_tensor,tensorMat_D hu,commutator,Matrix.sub_mul,Matrix.mul_sub]
  simp only [form_add,form_sub,form_smul,form_one,left_outer,right_outer,
    form_Hess (cd3_to2 hu),form_D_Hess hu]
  have hh := (cd3_to2 hu).isSymmSndFDerivAt (by simp)
  rw [show D2 u x b a = D2 u x a b from hh.eq _ _,show D2 u x x c = D2 u x c x from hh.eq _ _]
  ring

theorem codazzi (hu : ContDiffAt ℝ 3 u x) (a b c : E n) :
    form (covariant u x a) b c = form (covariant u x c) b a := by
  have hh := (cd3_to2 hu).isSymmSndFDerivAt (by simp)
  have he : D3 u x a b c = D3 u x c b a := by
    rw [D3_right hu a b c,D3_left hu a c,D3_right hu c a b]
  rw [covariant_form hu,covariant_form hu,he,
    show D2 u x b a = D2 u x a b from hh.eq _ _,show D2 u x c b = D2 u x b c from hh.eq _ _,
    show D2 u x c a = D2 u x a c from hh.eq _ _,real_inner_comm c b,real_inner_comm c a,
    real_inner_comm b a]
  ring

end CapillaryCM.Round
