import CapillaryCM.Rank.Transfer
import CapillaryCM.Realization

/-! # The two coordinate descriptions on an acute cap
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

theorem model_change (hθ : Acute θ) (x : E n) :
    modelPoint θ (changeChart x) = zeta (Real.tan θ) x := by
  rw [modelPoint,stereo_changeChart,← zeta_rhs hθ,translate,add_sub_cancel_right]

def AffineRep (θ : ℝ) (σ : E (n+1) → ℝ) (u : E n → ℝ) :=
  EqOn (support u) (Wide.pull θ σ) (disk n (Real.tan θ))

theorem AffineRep.eq (he : AffineRep θ σ u) (hx : x ∈ disk n (Real.tan θ)) :
    σ (zeta (Real.tan θ) x) = u x / w x := (he hx).symm

theorem AffineRep.represents (he : AffineRep θ σ u) (hθ : Acute θ) :
    Represents θ σ (toRound u) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := (changeChart_bijOn n hθ).surjOn hz
  rw [Function.comp_apply,model_change hθ,toRound_rescale,he.eq hx]

theorem Represents.affine (he : Represents θ σ u) (hθ : Acute θ) :
    AffineRep θ σ (localLift (north n) u) := by
  intro x hx
  have hh := he (changeChart_region hθ hx)
  rw [Function.comp_apply,model_change hθ] at hh
  change localLift (north n) u x / w x = σ (zeta (Real.tan θ) x)
  rw [← hh,rescale,localLift,multiplier_eq (north_region x),north_transition]
  field_simp [(w_pos x).ne']

theorem AffineRep.extend (hθ : Acute θ) (hs : ContDiffOn ℝ 2 σ (unitCap n θ)) :
    ∃ u, C2 (Real.tan θ) u ∧ AffineRep θ σ u := by
  obtain ⟨v,hv,he⟩ := Represents.extend (m:=2) (of_acute hθ) hs
  exact ⟨_,fun x _ => localLift_cd (north_region x) (by simp) hv.contDiffAt,he.affine hθ⟩

theorem AffineRep.sigma (he : AffineRep θ σ u) (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hx : x ∈ disk n (Real.tan θ)) (hk : k ≤ n) :
    roundSigma θ k σ (zeta (Real.tan θ) x) = sigma k u x := by
  have hc : C2 (radius θ) (toRound u) := fun _ hz => toRound_reg hθ (by simp) hu hz
  rw [← model_change hθ,(he.represents hθ).sigma (of_acute hθ) hc (changeChart_region hθ hx) hk,
    toRound_sigma hθ hu hx hk]

theorem AffineRep.robin (he : AffineRep θ σ u) (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hs : CapillaryFunction θ σ) : Robin (Real.tan θ) u := by
  intro x hx
  have hc : C2 (radius θ) (toRound u) := fun _ hz => toRound_reg hθ (by simp) hu hz
  have hr := (he.represents hθ).robin (of_acute hθ) hc hs
  have hh := toRound_height hθ hu (mem_disk.mpr hx.le)
  rw [height_boundary hr (changeChart_rim hθ hx),mul_zero,height] at hh
  exact (sub_eq_zero.mp hh).symm

theorem AffineRep.cap (he : AffineRep θ σ u) (hθ : Acute θ) (hu : C2 (Real.tan θ) u)
    (hs : CapillaryFunction θ σ) (hp : ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < tensor θ σ q b b) :
    Cap (Real.tan θ) u := by
  have hc : C2 (radius θ) (toRound u) := fun _ hz => toRound_reg hθ (by simp) hu hz
  refine ⟨hu,?_,he.robin hθ hu hs⟩
  intro x hx a ha
  have hz := changeChart_region hθ hx
  have hn := (map_ne_zero_iff _ (transition_inj (north_region x))).mpr ha
  have hh := hp _ ((model_bijective n (of_acute hθ)).mapsTo hz) _ hn
  rw [(he.represents hθ).tensor_eq (of_acute hθ) hc hz] at hh
  have hh' := localLift_D2 (north_region x) (hc _ hz) a a
  rw [north_toRound] at hh'
  rw [hh']
  exact mul_pos (multiplier_pos (north_region x)) (pos_of_mul_pos_right hh (scale_pos _).le)

theorem AffineRep.add (he : AffineRep θ σ u) (hg : AffineRep θ Φ v) (t : ℝ) :
    AffineRep θ (σ + t • Φ) (u + t • v) := by
  intro x hx
  change (u x + t * v x) / w x = σ (zeta (Real.tan θ) x) + t * Φ (zeta (Real.tan θ) x)
  rw [he.eq hx,hg.eq hx,add_div,mul_div_assoc]

end CapillaryCM.Round
