import CapillaryCM.Rank.Rim

/-! # The one-homogeneous operator in Theorem 3.1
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

variable {H Y : Mat n}

def Froot (k : ℕ) (H : Mat n) := (recipSigma k 0 H)⁻¹

def dotF (k : ℕ) (H : Mat n) := fderiv ℝ (Froot k) H

/-- The diagonal entry in the unit conormal direction. -/
def normalEntry (R : ℝ) (x : E n) (H : Mat n) := form H x x / R^2

def normalF (R : ℝ) (k : ℕ) (x : E n) (H : Mat n) :=
  dotF k H ((R^2)⁻¹ • outer x x)

theorem Froot_eq (hp : 0 < scaledSigma k 0 H) :
    Froot k H = ((n.choose k:ℝ) * md k H 1) ^ (1 / (k:ℝ)) := by
  rw [Froot,recipSigma,neg_div,Real.rpow_neg hp.le,inv_inv,scaled_zero]

theorem Froot_diff (hp : 0 < scaledSigma k 0 H) : DifferentiableAt ℝ (Froot k) H :=
  ((recipSigma_fixed hp).differentiableAt (by simp)).inv (Real.rpow_pos_of_pos hp _).ne'

theorem dotF_eq (hp : 0 < scaledSigma k 0 H) (Y : Mat n) :
    dotF k H Y = (Froot k H)^2 * lin k 0 H Y := by
  have hd := (recipSigma_fixed hp).differentiableAt (by simp)
  have he := (hasDerivAt_inv (show recipSigma k 0 H ≠ 0 from (Real.rpow_pos_of_pos hp _).ne')).comp_hasFDerivAt H hd.hasFDerivAt
  rw [dotF,show fderiv ℝ (Froot k) H = _ from he.fderiv]
  change -(recipSigma k 0 H ^ 2)⁻¹ * fderiv ℝ (recipSigma k 0) H Y =
    ((recipSigma k 0 H)⁻¹)^2 * (-fderiv ℝ (recipSigma k 0) H Y)
  rw [inv_pow]
  ring

theorem Froot_euler (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 0 < scaledSigma k 0 H) :
    dotF k H H = Froot k H := by
  have h : 0 < recipSigma k 0 H := Real.rpow_pos_of_pos hp _
  rw [dotF_eq hp,lin_self hk hkn hp,Froot]
  field_simp

theorem normalF_pos (hR : 0 < R) (hx : ‖x‖ = R)
    (hk : 1 ≤ k) (hkn : k < n) (hh : H.PosSemidef) (hp : 0 < scaledSigma k 0 H) :
    0 < normalF R k x H := by
  have hf : 0 < Froot k H := inv_pos.mpr (Real.rpow_pos_of_pos hp _)
  rw [normalF,map_smul,smul_eq_mul,dotF_eq hp]
  exact mul_pos (by positivity) (mul_pos (sq_pos_of_pos hf)
    (lin_strict hk hkn hh hp (norm_pos_iff.mp (by rwa [hx]))))

end CapillaryCM.Round
