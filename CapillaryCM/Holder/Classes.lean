import CapillaryCM.Representation
import CapillaryCM.OpenRegularity
import CapillaryCM.Kernel

/-! # The Hölder spaces and the solvability sets in §5
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide
open scoped Matrix.Norms.Elementwise

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

open scoped NNReal
open CapillaryLp.DiskSpace (Regular regular_smooth)
open Round (AffineRep CapillaryFunction)
variable {α : ℝ≥0} {m : ℕ}

/-- The Hölder norm is taken in the global affine chart of the acute cap.
The Robin condition is part of the definition of a capillary function. -/
structure HolderSolution (θ : ℝ) (k m : ℕ) (α : ℝ≥0) (Φ σ : E (n+1) → ℝ) : Prop where
  regular : Regular (Real.tan θ) α (m+2) (Wide.pull θ σ)
  capillary : CapillaryFunction θ σ
  strict : ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < Round.tensor θ σ q b b
  equation : EqOn (roundSigma θ k σ) Φ (unitCap n θ)

/-- The set 𝒜ₖ for the determinant and the path of Theorem 5.3. -/
def momentSet (θ : ℝ) (k m : ℕ) (α : ℝ≥0) (P : unitInterval → E (n+1) → ℝ) :
    Set unitInterval :=
  {t | ∃ σ, HolderSolution θ k m α (P t) σ ∧ BalancedOnCap θ σ}

/-- The set S for the even path of Theorem 1.2. -/
def evenSet (θ : ℝ) (k m : ℕ) (α : ℝ≥0) (P : unitInterval → E (n+1) → ℝ) :
    Set unitInterval :=
  {t | ∃ σ, HolderSolution θ k m α (P t) σ ∧ EvenOnCap θ σ}

theorem Round.AffineRep.even (he : AffineRep θ σ u) (hθ : Acute θ) :
    EvenOnCap θ σ ↔ EvenOn (Real.tan θ) u := by
  rw [even_iff hθ he]
  constructor
  · intro h x hx
    have hh := h x hx
    rw [support,support,w_neg] at hh
    exact (div_left_inj₀ (w_pos x).ne').mp hh
  intro h x hx
  rw [support,support,w_neg,h x hx]

theorem Round.AffineRep.balanced (he : AffineRep θ σ u) (hθ : Acute θ)
    (hu : C2 (Real.tan θ) u) : BalancedOnCap θ σ ↔ Steiner (Real.tan θ) u :=
  balance_iff hθ (hu.cont.div w_smooth.continuous.continuousOn (fun x _ => (w_pos x).ne')) he

namespace Holder

abbrev Condition (n : ℕ) := (E (n+1) → ℝ) → Prop

/-- In the first argument of §5, C consists of the n moment conditions.
For the even continuation C is invariance under horizontal reflection. -/
def B₁ (θ : ℝ) (m : ℕ) (α : ℝ≥0) (C : Condition n) (σ : E (n+1) → ℝ) : Prop :=
  Regular (Real.tan θ) α (m+2) (Wide.pull θ σ) ∧ CapillaryFunction θ σ ∧ C σ

def B₂ (θ : ℝ) (m : ℕ) (α : ℝ≥0) (C : Condition n) (Φ : E (n+1) → ℝ) : Prop :=
  Regular (Real.tan θ) α m (Wide.pull θ Φ) ∧ C Φ

def Definite (θ : ℝ) (σ : E (n+1) → ℝ) : Prop :=
  ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < Round.tensor θ σ q b b

end Holder

theorem Round.AffineRep.regular (he : AffineRep θ σ u) (hα : 0 < α) (ha : α ≤ 1) :
    Regular (Real.tan θ) α m (Wide.pull θ σ) ↔ Regular (Real.tan θ) α m u := by
  have hw : Smooth (Real.tan θ) (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  have hi : Smooth (Real.tan θ) (fun x : E n => (w x)⁻¹) :=
    fun _ _ => w_smooth.contDiffAt.inv (w_pos _).ne'
  constructor
  · intro hs
    apply (hs.mul (regular_smooth ha hw _) hα).congr
    intro x hx
    change Wide.pull θ σ x * w x = _
    rw [← he hx,support,div_mul_cancel₀ _ (w_pos x).ne']
  intro hu
  apply (hu.mul (regular_smooth ha hi _) hα).congr
  intro x hx
  exact (div_eq_mul_inv _ _).symm.trans (he hx)

end CapillaryCM
