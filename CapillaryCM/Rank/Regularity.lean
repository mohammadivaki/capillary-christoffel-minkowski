import CapillaryCM.Rank.Theorem
import CapillaryCM.Regularity.Four
import CapillaryCM.Round.Estimates

/-! # Theorem 3.1 and the extension to twice continuously differentiable supports
In the extension, the support and the positive datum are twice continuously differentiable.
The equation and the boundary condition imply Hölder continuity of the third derivatives
of the support.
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

theorem Represents.regular {j : WithTop ℕ∞} (he : Represents θ σ u) (hθ : Angle θ)
    (hj : j ≤ ∞) (hu : ContDiff ℝ j u) : ContDiffOn ℝ j σ (unitCap n θ) := by
  let G (q : E (n+1)) := project (translate θ q)
  have hc : ContDiffOn ℝ j G (unitCap n θ) := by
    intro q hq
    obtain ⟨x,_,rfl⟩ := (model_bijective n hθ).surjOn hq
    have hh : ContDiffAt ℝ j project (translate θ (modelPoint θ x)) := by
      rw [translate_model]
      exact (project_smooth x).of_le hj
    exact (hh.comp (modelPoint θ x) (f:=translate θ)
      (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
  have hd : ContDiff ℝ j (rescale u) := ((scale_smooth n).of_le hj).mul hu
  refine (hd.comp_contDiffOn hc).congr ?_
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  simp only [Function.comp_apply,G,translate_model,project_stereo]
  exact (he hx).symm

theorem equation_chart {j : ℕ∞} (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : ContDiffOn ℝ j Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hs : CapillaryFunction θ σ)
    (hn : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b)
    (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ)) :
    ∃ u m, Represents θ σ u ∧ ContDiff ℝ j m ∧
      Regularity.Equation (radius θ) k (fun x => (scale x)⁻¹) (height u) m u := by
  obtain ⟨u,hu,hU⟩ := Represents.extend (m:=2) hθ hs.regular
  have hu' : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  have hc' : ContDiffOn ℝ j (fun x => Φ (modelPoint θ x) / (n.choose k:ℝ))
      (disk n (radius θ)) :=
    (hc.comp ((Wide.model_smooth n θ).of_le (show (j:WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn
      (model_bijective n hθ).mapsTo).div_const _
  obtain ⟨m,hm,hM⟩ := extend_disk (m:=j) (radius_pos hθ) hc'
  let c (x : E n) := (scale x)⁻¹
  have hN : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have ht := (model_bijective n hθ).mapsTo
  have eq : Regularity.Equation (radius θ) k c (height u) m u := by
    refine ⟨hk,hkn,radius_pos hθ,hu',hU.robin hθ hu' hs,
      fun x _ => inv_pos.mpr (scale_pos x),?_,?_,?_⟩
    · intro x hx
      change (tensorMat u x).PosSemidef
      apply psd_form (tensorMat_symm (hu' x hx))
      intro b
      have hh := hn _ (ht hx) b
      rw [hU.form hθ hu' hx] at hh
      exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos (scale_pos x))
    · intro x hx
      rw [hM hx]
      exact div_pos (hp _ (ht hx)) hN
    intro x hx
    have hh := he (ht hx)
    rw [hU.sigma hθ hu' hx hkn,scaled_zero] at hh
    rw [hM hx,eq_div_iff hN.ne',mul_comm]
    exact hh
  exact ⟨u,m,hU,hm,eq⟩

theorem scale_inv_c3 (n : ℕ) (R : ℝ) : C3 (n:=n) R (fun x => (scale x)⁻¹) := fun x _ =>
    (((scale_smooth n).contDiffAt).of_le (by simp : (3:WithTop ℕ∞) ≤ ∞)).inv (scale_pos x).ne'

theorem holder_regularity (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hs : CapillaryFunction θ σ)
    (hn : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b)
    (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ)) :
    ∃ u, Represents θ σ u ∧ ContDiff ℝ 3 u ∧
      DiskSpace.Regular (radius θ) (Regularity.exponent n) 3 u := by
  obtain ⟨u,m,hU,hm,eq⟩ := equation_chart (j:=2) hθ hk hkn hc hp hs hn he
  have hh := eq.cubic (scale_inv_c3 _ _).c2 (fun _ _ => hm.contDiffAt)
  obtain ⟨v,hv,hV,hr⟩ := hh.extension eq.pos eq.range.low
  refine ⟨v,?_,by simpa using hv,hr⟩
  intro x hx
  rw [rescale,hV hx]
  exact hU hx

theorem regularity_three (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hs : CapillaryFunction θ σ)
    (hn : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b)
    (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ)) :
    ContDiffOn ℝ 3 σ (unitCap n θ) := by
  obtain ⟨u,hu,hc,_⟩ := holder_regularity hθ hk hkn hc hp hs hn he
  exact hu.regular hθ (by simp) hc

theorem regularity (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : ContDiffOn ℝ 3 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hs : CapillaryFunction θ σ)
    (hn : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b)
    (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ)) :
    ContDiffOn ℝ 4 σ (unitCap n θ) := by
  obtain ⟨u,m,hU,hm,eq⟩ := equation_chart (j:=3) hθ hk hkn hc hp hs hn he
  obtain ⟨v,hv,hV⟩ := eq.upgrade (scale_inv_c3 _ _) (fun _ _ => hm.contDiffAt)
  have hv' : Represents θ σ v := fun x hx => by
    rw [rescale,hV hx]
    exact hU hx
  exact hv'.regular hθ (by simp) hv

theorem Internal.full_rank (hθ : Nonobtuse θ) (hk : 1 ≤ k) (hkn : k < n)
    (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hcv : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ (invRoot k Φ) q b b)
    (hl : ∀ q ∈ unitCap n θ ∩ ground n, -(k:ℝ) * Real.cot θ ≤ conormal θ (Real.log ∘ Φ) q)
    (hs : CapillaryFunction θ σ)
    (hn : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b)
    (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ)) : FullRankConclusion θ σ :=
  theorem_3_1_classical hθ hk hkn hc hp hcv hl hs
    (regularity_three hθ.angle hk hkn.le hc hp hs hn he) hn he

/-- Theorem 3.1. The support is smooth and the contact angle is acute.
The equation implies smoothness of the datum. -/
theorem theorem_3_1 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hcv : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ (invRoot k Φ) q b b)
    (hl : ∀ q ∈ unitCap n θ ∩ ground n, -(k:ℝ) * Real.cot θ ≤ conormal θ (Real.log ∘ Φ) q)
    (hs : ContDiffOn ℝ ∞ σ (unitCap n θ))
    (hr : ∀ q ∈ unitCap n θ ∩ ground n, conormal θ σ q = Real.cot θ * σ q)
    (hn : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b)
    (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ)) : FullRankConclusion θ σ := by
  obtain ⟨v,hv,hev⟩ := Represents.extend (m:=⊤) (of_acute hθ) hs
  have ha := hev.affine hθ
  have hu : Smooth (Real.tan θ) (localLift (north n) v) :=
    fun x _ => localLift_cd (north_region x) (by simp) hv.contDiffAt
  have hc : ContDiffOn ℝ ∞ Φ (unitCap n θ) := by
    refine cap_regular_of_chart le_rfl hθ (smooth_sigma hu k) ?_
    intro x hx
    exact (ha.sigma hθ (fun y hy => (hu y hy).of_le (by simp)) hx hkn.le).symm.trans
      (he ((zeta_bijective n hθ).mapsTo hx))
  exact theorem_3_1_classical ⟨hθ.1,hθ.2.le⟩ hk hkn (hc.of_le (by simp)) hp hcv hl
    ⟨hs.of_le (by simp),hr⟩ (hs.of_le (by simp)) hn he

end CapillaryCM.Round
