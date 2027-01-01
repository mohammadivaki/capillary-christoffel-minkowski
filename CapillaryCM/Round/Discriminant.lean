import CapillaryCM.Round.Linearization

/-! # The mixed discriminant in Section 5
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

open Equiv

theorem discriminant_permutations (H : Fin n → Mat n) :
    mixedDiscriminant H = (1 / (n.factorial:ℝ)) *
      ∑ α : Perm (Fin n), ∑ β : Perm (Fin n),
        (Perm.sign α:ℝ) * (Perm.sign β:ℝ) * ∏ i : Fin n, H i (α i) (β i) := by
  rw [mixedDiscriminant_eq_sum_perm,Finset.sum_comm (f:=fun α β : Perm (Fin n) =>
    (Perm.sign α:ℝ) * (Perm.sign β:ℝ) * ∏ i : Fin n, H i (α i) (β i))]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun β => ?_
  refine Fintype.sum_equiv (Equiv.mulRight β⁻¹) _ _ fun α => ?_
  change _ = (Perm.sign (α * β⁻¹):ℝ) * ∏ i, H (β⁻¹ i) ((α * β⁻¹) i) i
  rw [Perm.sign_mul,Perm.sign_inv,Units.val_mul,Int.cast_mul]
  congr 1
  simpa using Equiv.prod_comp β (fun i => H (β⁻¹ i) ((α * β⁻¹) i) i)

def Q (θ : ℝ) (U : Fin n → E (n+1) → ℝ) (q : E (n+1)) :=
  (1 / (n.factorial:ℝ)) * ∑ α : Perm (Fin n), ∑ β : Perm (Fin n),
    (Perm.sign α:ℝ) * (Perm.sign β:ℝ) *
      ∏ i : Fin n, raised (metricMatrix θ q) (radiiMatrix θ (U i) q) (α i) (β i)

theorem Q_eq (θ : ℝ) (U : Fin n → E (n+1) → ℝ) (q : E (n+1)) :
    Q θ U q = mixedTerm θ U q :=
  (discriminant_permutations (fun i => raised (metricMatrix θ q)
    (radiiMatrix θ (U i) q))).symm

theorem sigma_Q (hθ : Angle θ) (hk : k ≤ n) (hq : q ∈ unitCap n θ) (σ : E (n+1) → ℝ) :
    roundSigma θ k σ q = (n.choose k:ℝ) * Q θ (copies n k σ (weight θ)) q := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [Q_eq,mixedTerm_copies hθ hk hq,mul_div_cancel₀ _ hc.ne']

def Qk (θ : ℝ) (k : ℕ) (σ Φ : E (n+1) → ℝ) (q : E (n+1)) :=
  slot k (radiiMatrix θ σ q) (metricMatrix θ q) (radiiMatrix θ Φ q) / (metricMatrix θ q).det

theorem Qk_eq (hθ : Angle θ) (hn : 0 < n) (hq : q ∈ unitCap n θ) (σ Φ : E (n+1) → ℝ) :
    Qk θ k σ Φ q = Q θ (Function.update (copies n k σ (weight θ)) ⟨0,hn⟩ Φ) q := by
  rw [Q_eq,mixedTerm,discriminant_raised (metricMatrix_pos θ q),Qk,slot_apply hn]
  refine congrArg (· / (metricMatrix θ q).det) (congrArg mixedDiscriminant (funext fun i => ?_))
  by_cases hi : i = ⟨0,hn⟩
  · simp [hi]
  simp only [Function.update_of_ne hi,copies]
  split
  · rfl
  exact (radii_weight hθ hq).symm

theorem Qk_diagonal (hk : 1 ≤ k) (hkn : k ≤ n) (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) :
    roundSigma θ k σ q = (n.choose k:ℝ) * Qk θ k σ σ q := by
  rw [Qk,slot_left hk hkn,roundSigma,mul_div_assoc]

end CapillaryCM.Round
