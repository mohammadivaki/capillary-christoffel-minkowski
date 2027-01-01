import CapillaryCM.Alexandrov.Coordinates
import CapillaryCM.Alexandrov.Disk

/-! # The local Aleksandrov–Fenchel inequality (5.1)

This is the case of the local inequality of Mei, Wang, Weng and Xia used in Lemma 5.4.
The stereographic chart covers the cap for every angle strictly between 0 and π.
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

theorem capillary_af (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : CapillarySurface θ Γ K ν) (hf : CapillaryFunction θ Φ) :
    let s := capSupport θ Γ ν
    Qpair θ k s s Φ = Qpair θ k s Φ s ∧
    Qpair θ k s s s * Qpair θ k s Φ Φ ≤ Qpair θ k s Φ s ^ 2 ∧
    (Qpair θ k s s s * Qpair θ k s Φ Φ = Qpair θ k s Φ s ^ 2 ↔
      ∃ (a : ℝ) (p : E (n+1)), p ∈ ground n ∧
        ∀ q ∈ unitCap n θ, Φ q = a * s q + ⟪p,q⟫) := by
  let s := capSupport θ Γ ν
  have hn := hk.trans hkn
  obtain ⟨g,hg,he⟩ := Represents.extend (m:=3) hθ
    (show ContDiffOn ℝ 3 s (unitCap n θ) from (support_smooth h hθ).of_le (by simp))
  have hc : C3 (radius θ) g := fun _ _ => hg.contDiffAt
  have ht : Test (radius θ) g := ⟨hc.c2,he.robin hθ hc.c2 (lemma_2_2_boundary hθ h)⟩
  obtain ⟨v,hv,hV⟩ := Represents.extend (m:=2) hθ hf.regular
  have hd : C2 (radius θ) v := fun _ _ => hv.contDiffAt
  have hu : Test (radius θ) v := ⟨hd,hV.robin hθ hd hf⟩
  dsimp only
  rw [chart_pair hθ hn k he hV he ht hu,chart_pair hθ hn k he he hV ht ht,
    chart_pair hθ hn k he he he ht ht,chart_pair hθ hn k he hV hV ht hu,
    ← chart_equality hθ he hV]
  exact disk_inequality hθ hk hkn h he ht hc hu

end CapillaryCM.Round
