import CapillaryCM.Rank.Log
import CapillaryCM.Rank.Dichotomy
import CapillaryCM.Rank.Eigenvalue

/-! # Theorem 3.1

The lower test argument uses three derivatives of the support on the closed cap.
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

theorem RankData.positive (h : RankData R k f u) (hp : Positive R u) :
    ∀ x ∈ disk n R, (tensorMat u x).PosDef := by
  rcases h.dichotomy with hz|hh
  · obtain ⟨x,hx,he⟩ := definite_somewhere h.pos h.upper h.regular.c2 h.robin hp
    exact (hz _ hx he).elim
  exact hh

def FullRankConclusion (θ : ℝ) (σ : E (n+1) → ℝ) : Prop :=
  ((∀ q ∈ unitCap n θ, smallest θ σ q = 0) ∨ ∀ q ∈ unitCap n θ, 0 < smallest θ σ q) ∧
  ((∀ q ∈ unitCap n θ, 0 < σ q) → ∀ q ∈ unitCap n θ, 0 < smallest θ σ q)

theorem RankData.full_rank (hθ : Angle θ) (h : RankData (radius θ) k f u)
    (he : Represents θ σ u) : FullRankConclusion θ σ := by
  have hn := lt_of_le_of_lt (Nat.zero_le k) h.high
  have hpos : (∀ x ∈ disk n (radius θ), (tensorMat u x).PosDef) →
      ∀ q ∈ unitCap n θ, 0 < smallest θ σ q := by
    intro hp q hq
    obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
    exact (he.smallest_pos hn hθ h.regular.c2 hx).mpr (hp _ hx)
  constructor
  · refine h.dichotomy.imp ?_ hpos
    intro hz q hq
    obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
    exact (he.smallest_zero hn hθ h.regular.c2 hx (h.semidef _ hx)).mpr (hz _ hx)
  intro hp
  apply hpos
  apply h.positive
  intro x hx
  have hh := hp _ ((model_bijective n hθ).mapsTo hx)
  rw [he.eq hx] at hh
  exact pos_of_mul_pos_right hh (scale_pos x).le

theorem theorem_3_1_classical (hθ : Nonobtuse θ) (hk : 1 ≤ k) (hkn : k < n)
    (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hcv : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ (invRoot k Φ) q b b)
    (hl : ∀ q ∈ unitCap n θ ∩ ground n, -(k:ℝ) * Real.cot θ ≤ conormal θ (Real.log ∘ Φ) q)
    (hs : CapillaryFunction θ σ) (hreg : ContDiffOn ℝ 3 σ (unitCap n θ))
    (hn : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b)
    (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ)) : FullRankConclusion θ σ := by
  have hi : ContDiffOn ℝ 2 (invRoot k Φ) (unitCap n θ) :=
    fun q hq => (hc q hq).rpow_const_of_ne (hp q hq).ne'
  obtain ⟨f,hf,hF⟩ := Represents.extend (m:=2) hθ.angle hi
  obtain ⟨u,hu,hU⟩ := Represents.extend (m:=3) hθ.angle hreg
  have hd := rankData hθ hk hkn hp hcv hl hs hn he (fun _ _ => hf.contDiffAt) hF
    (fun _ _ => hu.contDiffAt) hU
  exact hd.full_rank hθ.angle hU

end CapillaryCM.Round
