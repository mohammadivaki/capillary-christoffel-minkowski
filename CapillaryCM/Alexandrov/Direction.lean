import CapillaryCM.Green.Minkowski
import CapillaryCM.Alexandrov.Positive

/-! # The reference direction for each elementary symmetric function
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

variable {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)} {ν : E (n+1) → E (n+1)}
    {Φ σ : E (n+1) → ℝ} {q : E (n+1)} {z : E n}

theorem Test.shift (hg : Test R g) (z : E n) :
    Test R (g + ⇑(innerSL ℝ z)) ∧ EqOn (tensorMat (g + ⇑(innerSL ℝ z))) (tensorMat g) (disk n R) := by
  refine ⟨hg.add (Test.linear _ _),fun x hx => ?_⟩
  have he := tensorMat_add (hg.reg _ hx) (linear_c2 R (innerSL ℝ z) x hx) 1
  simpa only [one_smul,linear_tensor,add_zero] using he

theorem support_definite (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (he : Represents θ (capSupport θ Γ ν) g) (hg : Test (radius θ) g) :
    Definite (radius θ) g := by
  intro x hx
  have hh := radiiMatrix_pos h hθ ((model_bijective n hθ).mapsTo hx)
  rw [he.matrix hθ hg.reg hx] at hh
  have ht := hh.smul (inv_pos.mpr (pow_pos (scale_pos x) 2))
  rwa [inv_smul_smul₀ (pow_ne_zero _ (scale_pos x).ne')] at ht

theorem Reference.exists (hθ : Angle θ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hg : Test (radius θ) g) (hc : C3 (radius θ) g) (hp : Definite (radius θ) g)
    (hz : Positive (radius θ) (g + ⇑(innerSL ℝ z))) :
    ∃ b m, Reference (radius θ) k m g b := by
  rcases hkn.lt_or_eq with hkn|rfl
  · obtain ⟨b,hb,ho,hs,hr,_⟩ := standard_model (by omega : 0 < n) hθ
    have hg' : C3 (radius θ) b := fun _ _ => hb.contDiffAt.of_le (by simp)
    have hh := fun x hx => ho.model_tensor hθ hg'.c2 (x:=x) hx
    refine ⟨b,k,hk,hkn,⟨hg'.c2,hr⟩,hg',hs,?_,?_⟩
    · intro x hx
      rw [hh x hx]
      exact PosDef.one
    intro x hx D
    rw [hh x hx,two_identity hk hkn]
  obtain ⟨ht,he⟩ := hg.shift z
  refine ⟨_,_,show 1 ≤ k-1 by omega,by omega,ht,fun x hx =>
    (hc x hx).add (innerSL ℝ z).contDiff.contDiffAt,hz,?_,?_⟩
  · intro x hx
    rw [he hx]
    exact hp x hx
  intro x hx D
  rw [he hx,two_top hn]

theorem Test.positive_self (hg : Test R g) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hp : Definite R g) (hz : Positive R (g + ⇑(innerSL ℝ z))) :
    0 < Qform R k g g g := by
  obtain ⟨ht,he⟩ := hg.shift z
  have ho : EqOn (Qop k g (g + ⇑(innerSL ℝ z))) (Qop k g g) (disk n R) := by
    intro x hx
    rw [op_eq,op_eq,he hx]
  have hi := hg.form_pos ht hg hR (hk.trans hkn) hp hz hp k
  rw [hg.symmetric ht hg hR hk hkn,Qform,pair_congr ho] at hi
  exact hi

end CapillaryCM.Alexandrov
