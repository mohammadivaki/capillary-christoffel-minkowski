import CapillaryCM.Rank.Regularity
import CapillaryCM.Kernel

/-! # Applying Theorem 3.1 to the limiting equation on the cap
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

theorem AffineRep.nonnegative (he : AffineRep θ σ u) (hθ : Acute θ)
    (hu : C2 (Real.tan θ) u) (hh : ∀ x ∈ disk n (Real.tan θ), ∀ b, 0 ≤ D2 u x b b) :
    ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ Round.tensor θ σ q b b := by
  intro q hq b
  obtain ⟨z,hz,rfl⟩ := (model_bijective n (of_acute hθ)).surjOn hq
  have hc : C2 (radius θ) (toRound u) := fun _ h => toRound_reg hθ (by simp) hu h
  rw [(he.represents hθ).tensor_eq (of_acute hθ) hc hz]
  exact mul_nonneg (scale_pos _).le (toRound_convex hθ hu hh hz b)

theorem data_log_condition (hθ : Acute θ) (hk : 1 ≤ k)
    (hp : ∀ q ∈ unitCap n θ, 0 < Φ q) (he : AffineRep θ (invRoot k Φ) f)
    (hf : ConvexDatum (Real.tan θ) f) :
    ∀ q ∈ unitCap n θ ∩ ground n, -(k:ℝ) * Real.cot θ ≤ conormal θ (Real.log ∘ Φ) q := by
  rintro q ⟨hq,hg⟩
  have ha : Nonobtuse θ := ⟨hθ.1,hθ.2.le⟩
  obtain ⟨z,hz,rfl⟩ := (model_bijective n ha.angle).surjOn hq
  have h := (model_rim ha.angle).mp hg
  have hc : C2 (radius θ) (toRound f) := fun _ h => toRound_reg hθ (by simp) hf.reg h
  apply (log_rim ha hk hp (he.represents hθ) hc h).mpr
  have hh := inverseChangeChart_rim hθ h
  have hi := hf.boundary _ hh
  rw [toRound_height hθ hf.reg (mem_disk.mpr hh.le),changeChart_inverseChangeChart hθ hz] at hi
  have := w_pos (inverseChangeChart z)
  exact nonneg_of_mul_nonneg_right hi (by positivity)

theorem AffineRep.cap_of_rank (he : AffineRep θ σ u) (hθ : Acute θ) (hn : 0 < n)
    (hu : C2 (Real.tan θ) u) (hr : Robin (Real.tan θ) u)
    (hp : Positive (Real.tan θ) u) (hf : FullRankConclusion θ σ) : Cap (Real.tan θ) u := by
  have hpos : ∀ q ∈ unitCap n θ, 0 < σ q := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    exact (support_pos hp _ hx).trans_eq (he hx)
  have hc : C2 (radius θ) (toRound u) := fun _ h => toRound_reg hθ (by simp) hu h
  refine ⟨hu,fun x hx => ?_,hr⟩
  have hz := changeChart_region hθ hx
  have hh := ((he.represents hθ).smallest_pos hn (of_acute hθ) hc hz).mp
    (hf.2 hpos _ ((model_bijective n (of_acute hθ)).mapsTo hz))
  have hl := (localLift_positive (north_region x) (hc _ hz)
    (tensorMat_symm (hc _ hz))).mpr hh
  rwa [north_toRound] at hl

theorem affine_rank (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : Positive (Real.tan θ) φ) (hf : ConvexDatum (Real.tan θ) (root k φ))
    (hsmooth : Smooth (Real.tan θ) u) (hu : ConvexRobin (Real.tan θ) u)
    (hpos : Positive (Real.tan θ) u) (he : EqOn (sigma k u) φ (disk n (Real.tan θ))) :
    Cap (Real.tan θ) u := by
  let Φ := φ ∘ coordinates (Real.tan θ)
  have hΦ : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ)) := by
    intro x _
    simp only [Φ,Wide.pull,Function.comp_apply,coordinates_zeta]
  have hr : AffineRep θ (invRoot k Φ) (root k φ) := by
    intro x hx
    rw [support,root,lift,mul_div_cancel_left₀ _ (w_pos x).ne']
    exact invRoot_pull k hΦ hx
  have hΦp : ∀ q ∈ unitCap n θ, 0 < Φ q := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    exact (hp _ hx).trans_eq (hΦ hx)
  obtain ⟨σ,hs,hs'⟩ := variation_on_cap hθ hu.reg.c2 hu.robin
  have hσ : ContDiffOn ℝ ∞ σ (unitCap n θ) :=
    cap_regular_of_chart le_rfl hθ (φ:=support u)
      (fun x hx => (hsmooth x hx).div w_smooth.contDiffAt (w_pos x).ne') hs
  apply hs.cap_of_rank hθ (hk.trans hkn.le) hu.reg.c2 hu.robin hpos
  refine theorem_3_1 hθ hk hkn hΦp (hr.nonnegative hθ hf.reg hf.convex)
    (data_log_condition hθ hk hΦp hr hf) hσ hs'.boundary (hs.nonnegative hθ hu.reg.c2 hu.nn) ?_
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  exact (hs.sigma hθ hu.reg.c2 hx hkn.le).trans ((he hx).trans (hΦ hx))

end CapillaryCM.Round
