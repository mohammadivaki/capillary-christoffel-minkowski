import CapillaryCM.Alexandrov.Coordinates
import CapillaryCM.Green.Balance

/-! # Self-adjointness of the linearized operator on the cap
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

open CapillaryCM.Alexandrov

variable {Ψ : E (n+1) → ℝ}

theorem testing_chart (hθ : Angle θ) (hf : CapillaryFunction θ Φ) :
    ∃ v, Represents θ Φ v ∧ Test (radius θ) v := by
  obtain ⟨v,hv,he⟩ := Represents.extend (m:=2) hθ hf.regular
  have hc : C2 (radius θ) v := fun _ _ => hv.contDiffAt
  exact ⟨v,he,hc,he.robin hθ hc hf⟩

theorem Qpair_symmetric (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hf : CapillaryFunction θ Φ) (hg : CapillaryFunction θ Ψ) :
    Qpair θ k σ Ψ Φ = Qpair θ k σ Φ Ψ := by
  obtain ⟨g,he,ht⟩ := testing_chart hθ hs
  obtain ⟨v,hv,hu⟩ := testing_chart hθ hf
  obtain ⟨u,hw,hh⟩ := testing_chart hθ hg
  rw [chart_pair hθ (hk.trans hkn) k he hv hw ht hu,
    chart_pair hθ (hk.trans hkn) k he hw hv ht hh]
  exact ht.symmetric hh hu (radius_pos hθ) hk hkn

theorem linearized_pair (hθ : Angle θ) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hf : CapillaryFunction θ Φ) (Ψ : E (n+1) → ℝ) :
    capIntegral θ (fun q => Ψ q * linearized θ k σ Φ q) =
      (k:ℝ) * (n.choose k:ℝ) * Qpair θ k σ Ψ Φ := by
  rw [Qpair,capIntegral,capIntegral,← integral_const_mul]
  refine setIntegral_congr_fun (unitCap_compact n hθ).measurableSet fun q hq => ?_
  rw [linearized_Qk hθ hkn hs.regular hf.regular hq]
  ring

theorem self_adjoint (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hf : CapillaryFunction θ Φ) (hg : CapillaryFunction θ Ψ) :
    capIntegral θ (fun q => Ψ q * linearized θ k σ Φ q) =
      capIntegral θ (fun q => Φ q * linearized θ k σ Ψ q) := by
  rw [linearized_pair hθ hkn hs hf,linearized_pair hθ hkn hs hg,
    Qpair_symmetric hθ hk hkn hs hf hg]

theorem horizontal_matrix (hθ : Angle θ) (z : E n) (hq : q ∈ unitCap n θ) :
    radiiMatrix θ (horizontalLinear z) q = 0 := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  rw [(horizontal_rep θ z).matrix hθ (linear_c2 _ _) hx,linear_tensor,smul_zero]

theorem linearized_balanced (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hf : CapillaryFunction θ Φ) :
    BalancedOnCap θ (linearized θ k σ Φ) := by
  intro i
  have hp := horizontal_capillary hθ (e (n:=n) i)
  change capIntegral θ (fun q => horizontalLinear (e i) q * _) = 0
  rw [self_adjoint hθ hk hkn hs hf hp,capIntegral]
  refine Eq.trans (setIntegral_congr_fun (unitCap_compact n hθ).measurableSet
    (g:=fun _ => (0:ℝ)) (fun q hq => ?_)) (integral_zero _ _)
  rw [linearized_Qk hθ hkn hs.regular hp.regular hq,Qk,
    horizontal_matrix hθ _ hq,map_zero,zero_div,mul_zero,mul_zero]

end CapillaryCM.Round
