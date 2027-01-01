import CapillaryCM.Round.Adjoint
import CapillaryCM.Round.Radii
import CapillaryCM.Geometry

/-! # The horizontal moment identity following Definition 2.3

The linearized operator applied to v is the contraction of the derivative
of the elementary symmetric function with the tensor of v. The two
equalities below apply to the unnormalized elementary symmetric function.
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

namespace Round

theorem linearized_diagonal (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hq : q ∈ unitCap n θ) :
    linearized θ k σ σ q = (k:ℝ) * roundSigma θ k σ q := by
  rw [linearized_Qk hθ hkn hs.regular hs.regular hq,Qk_diagonal hk hkn,mul_assoc]

/-- Integration by parts with two capillary functions. -/
theorem first_variation_identity (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hv : CapillaryFunction θ Φ) :
    (∫ q in unitCap n θ, roundSigma θ k σ q * Φ q ∂μHE[n]) =
      1 / (k:ℝ) * ∫ q in unitCap n θ, linearized θ k σ Φ q * σ q ∂μHE[n] := by
  have ht : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have he := self_adjoint hθ hk hkn hs hs hv
  unfold capIntegral at he
  calc
    _ = 1 / (k:ℝ) * ∫ q in unitCap n θ, Φ q * linearized θ k σ σ q ∂μHE[n] := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (unitCap_compact n hθ).measurableSet fun q hq => ?_
      rw [linearized_diagonal hθ hk hkn hs hq]
      field_simp
    _ = _ := by
      rw [he]
      exact congrArg (1 / (k:ℝ) * ·) (setIntegral_congr_fun
        (unitCap_compact n hθ).measurableSet fun _ _ => mul_comm _ _)

/-- Both equalities on p. 6, with a horizontal coordinate as test function. -/
theorem horizontal_moment_identity (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (a : E n) :
    (∫ q in unitCap n θ, roundSigma θ k σ q * ⟪q,horizontal a⟫ ∂μHE[n]) =
      1 / (k:ℝ) * (∫ q in unitCap n θ, linearized θ k σ (horizontalLinear a) q * σ q ∂μHE[n]) ∧
    1 / (k:ℝ) * (∫ q in unitCap n θ, linearized θ k σ (horizontalLinear a) q * σ q ∂μHE[n]) = 0 := by
  have hv := horizontal_capillary hθ a
  refine ⟨first_variation_identity hθ hk hkn hs hv,?_⟩
  have hz : (∫ q in unitCap n θ, linearized θ k σ (horizontalLinear a) q * σ q ∂μHE[n]) = 0 := by
    refine Eq.trans (setIntegral_congr_fun (unitCap_compact n hθ).measurableSet
      (g:=fun _ => (0:ℝ)) (fun q hq => ?_)) (integral_zero _ _)
    rw [linearized_Qk hθ hkn hs.regular hv.regular hq,Qk,horizontal_matrix hθ a hq,
      map_zero,zero_div,mul_zero,zero_mul]
  rw [hz,mul_zero]

end Round

/-- The moment condition follows from the prescribed principal radii,
for all contact angles and without a separate assumption on the datum. -/
theorem Realizes.balanced (h : Realizes θ k Φ Γ) (hθ : Angle θ)
    (hk : 1 ≤ k) (hkn : k ≤ n) : BalancedOnCap θ Φ := by
  obtain ⟨K,ν,hs,he⟩ := h
  intro i
  obtain ⟨heq,hz⟩ := Round.horizontal_moment_identity hθ hk hkn
    (Round.lemma_2_2_boundary hθ hs) (e i)
  refine Eq.trans ?_ (heq.trans hz)
  refine setIntegral_congr_fun (unitCap_compact n hθ).measurableSet fun q hq => ?_
  rw [← Round.radii_esymm hθ hs hq hkn,he q hq,mul_comm]

end CapillaryCM
