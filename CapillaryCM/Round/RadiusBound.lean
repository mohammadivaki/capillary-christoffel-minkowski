import CapillaryCM.Round.Support

/-! # Bounds for the points of the enclosed body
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

variable {p : E (n+1)} {M : ℝ}

theorem mem_of_support (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hp : p ∈ ground n) (hl : ∀ q ∈ unitCap n θ, ⟪q,p⟫ ≤ capSupport θ Γ ν q) : p ∈ K := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hh := he.supported hθ.angle h (fun _ _ => hu.contDiffAt)
  refine (hh.iff hn hθ).mpr ⟨(show ⟪p,vertical n⟫ = 0 from hp).symm.le,fun x hx => ?_⟩
  have hm := hl _ ((model_bijective n hθ.angle).mapsTo hx)
  have heq : ⟪p,stereo x⟫ = ⟪modelPoint θ x,p⟫ := by
    conv_lhs => rw [← translate_model θ x]
    rw [translate,inner_add_right,real_inner_smul_right,
      show ⟪p,vertical n⟫ = 0 from hp,mul_zero,add_zero,real_inner_comm]
  exact heq.le.trans (hm.trans_eq (he hx).symm)

theorem radius_of_support (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hM : 0 ≤ M) (hm : ∀ q ∈ unitCap n θ, |capSupport θ Γ ν q| ≤ M)
    (hp : p ∈ K) : ‖p‖ ≤ M / Real.sin θ := by
  by_cases he : p = 0
  · rw [he,norm_zero]
    exact div_nonneg (hM) hθ.sin.le
  have hd := NormedSpace.norm_normalize he
  have hh := ConvexBody.inner_le_innerSupportFun (NormedSpace.normalize p) hp
  have hh' : ⟪p,NormedSpace.normalize p⟫ = ‖p‖ := by
    calc
      _ = ⟪‖p‖ • NormedSpace.normalize p,NormedSpace.normalize p⟫ := by
        rw [NormedSpace.norm_smul_normalize]
      _ = _ := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hd,one_pow,mul_one]
  exact hh'.symm.le.trans (hh.trans ((le_abs_self _).trans (lemma_4_2 hn hθ h hm hd)))

end CapillaryCM.Round
