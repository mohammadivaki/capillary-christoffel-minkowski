import CapillaryCM.Regularity.MotionSource
import CapillaryLp.ClosedRecovery
import CapillaryLp.RankAffine

/-! # Recovery of the second normal derivative

After tangential differentiation there is only one rank-one term to recover.
The mixed discriminant is affine in that term.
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

def remainder (R : ℝ) (c d u : E n → ℝ) (x : E n) : Mat n :=
  (c x / stretch R x ^ 2) • matOf n (residue R x (D2 u x)) + d x • 1

def omitted (R : ℝ) (c u : E n → ℝ) (x : E n) :=
  c x / stretch R x ^ 2 * (trim R x ^ 2 * D2 u x x x)

theorem restore (hR : 0 < R) (c d u : E n → ℝ) (x : E n) :
    remainder R c d u x + omitted R c u x • CapillaryLp.outer x x = curvature c d u x := by
  rw [remainder,omitted,residue,map_sub,map_smul,map_smul,matOf_Hess,matOf_spoke,smul_sub,
    smul_smul,smul_smul,div_mul_cancel₀ _ (pow_pos (stretch_pos hR x) 2).ne',curvature]
  abel

def symbol (k : ℕ) (c : E n → ℝ) (G : E n → Mat n) (x : E n) : DualMat n :=
  c x • secant k (G x) (G x)

theorem normal_symbol (hkn : k ≤ n) (R : ℝ) (c : E n → ℝ) (G : E n → Mat n) (x : E n) :
    normalCoeff R x (symbol k c G x) = trim R x ^ 2 *
      (c x * (k * slot k (G x) 1 (CapillaryLp.outer x x))) + radialGap R x := by
  rw [normalCoeff,symbol,matOf_spoke,secant_diag hkn]
  rfl

theorem Equation.positive_coefficient (e : Equation R k c d m u) (hx : x ∈ disk n R) :
    0 < normalCoeff R x (symbol k c (remainder R c d u) x) := by
  have hn : 0 < n := e.low.trans e.high
  have he : Elliptic (symbol k c (curvature c d u) x) :=
    (e.elliptic hx).smul (e.coeff x hx)
  have hh := normalCoeff_pos e.pos hx (L:=symbol k c (curvature c d u) x) he
  rw [normal_symbol e.high,← restore e.pos c d u x,slot_along_outer hn] at hh
  rwa [normal_symbol e.high]

theorem Equation.radial_eq (e : Equation R k c d m u) (hx : x ∈ disk n R) :
    normalCoeff R x (symbol k c (remainder R c d u) x) * D2 u x x x =
      stretch R x ^ 2 * (m x - md k (remainder R c d u x) 1) + residue R x (D2 u x) x x := by
  have hn : 0 < n := e.low.trans e.high
  have he := md_along_outer e.high hn (remainder R c d u x) 1 x x (omitted R c u x)
  rw [restore e.pos,e.eq _ hx] at he
  have hh : residue R x (D2 u x) x x = radialGap R x * D2 u x x x := by
    simp [residue,radialGap,spoke_eq]
    ring
  rw [normal_symbol e.high,he,add_sub_cancel_left,hh,omitted]
  have hs := stretch_pos e.pos x
  field_simp

end CapillaryCM.Regularity
