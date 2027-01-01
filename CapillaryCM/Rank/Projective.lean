import CapillaryCM.Rank.Transition

/-! # The Hessian of the homogeneous extension in the two charts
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

variable {O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)} {S : ℝ}

theorem transition_D (hy : y ∈ chartRegion O) (a : E n) :
    fderiv ℝ stereo (transition O y) (fderiv ℝ (transition O) y a) = O (fderiv ℝ direction y a) := by
  have he : stereo ∘ transition O =ᶠ[𝓝 y] O ∘ direction :=
    ((chartRegion_open O).eventually_mem hy).mono fun _ hz => transition_eq hz
  have hh := he.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ ((stereo_smooth n).differentiable (by simp) _)
    ((transition_cd hy).differentiableAt (by simp)),(O.hasFDerivAt.comp y
      (direction_diff y).hasFDerivAt).fderiv] at hh
  exact DFunLike.congr_fun hh a

theorem transition_metric (hy : y ∈ chartRegion O) (a b : E n) :
    D2 w y a b = multiplier O y * scale (transition O y) *
      ⟪fderiv ℝ (transition O) y a,fderiv ℝ (transition O) y b⟫ := by
  have hh := congrArg₂ (inner ℝ) (transition_D hy a) (transition_D hy b)
  rw [← roundMetric,metric_eq,O.inner_map_map,D_direction,D_direction,ambient_inner,
    ← metric,CapillaryLp.metric_eq] at hh
  rw [multiplier_eq hy]
  have hw := w_pos y
  field_simp at hh
  linarith only [hh]

theorem transition_inj (hy : y ∈ chartRegion O) :
    Function.Injective (fderiv ℝ (transition O) y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  by_contra hn
  have hh := D2_w_pos y hn
  rw [transition_metric hy,hb,inner_zero_left,mul_zero] at hh
  exact lt_irrefl _ hh

theorem transition_onto (hy : y ∈ chartRegion O) :
    Function.Surjective (fderiv ℝ (transition O) y) :=
  LinearMap.surjective_of_injective (f:=(fderiv ℝ (transition O) y).toLinearMap)
    (transition_inj hy)

theorem localLift_D2 (hy : y ∈ chartRegion O) (hu : ContDiffAt ℝ 2 u (transition O y))
    (a b : E n) :
    D2 (localLift O u) y a b = multiplier O y * formAt u (transition O y)
      (fderiv ℝ (transition O) y a) (fderiv ℝ (transition O) y b) := by
  have hz : ContDiffAt ℝ 2 (transition O) y := (transition_cd hy).of_le (by simp)
  have hl : ContDiffAt ℝ 2 (multiplier O) y := (multiplier_cd O).contDiffAt.of_le (by simp)
  have hv : D2V (fun z => multiplier O z • transition O z) y a b = 0 := by
    rw [transition_affine hy]
    rfl
  rw [D2V_smul hl hz,multiplier_D2,transition_metric hy] at hv
  have he := congrArg (fderiv ℝ u (transition O y)) hv
  change D2 (fun z => multiplier O z * (u ∘ transition O) z) y a b = _
  rw [D2_mul hl (hu.comp y hz),D2_comp hu hz,
    fderiv_comp _ (cd2_diff hu) (cd2_diff hz),multiplier_D2,transition_metric hy]
  simp only [map_add,map_smul,smul_eq_mul,map_zero] at he
  simp only [formAt,altitude,height,Function.comp_apply,ContinuousLinearMap.comp_apply]
  linarith only [he]

theorem localLift_form (hy : y ∈ chartRegion O) (hu : ContDiffAt ℝ 2 u (transition O y))
    (a b : E n) :
    D2 (localLift O u) y a b = multiplier O y * scale (transition O y) *
      form (tensorMat u (transition O y)) (fderiv ℝ (transition O) y a)
        (fderiv ℝ (transition O) y b) := by
  rw [mul_assoc,tensorMat_pair hu,localLift_D2 hy hu]

theorem localLift_positive (hy : y ∈ chartRegion O) (hu : ContDiffAt ℝ 2 u (transition O y))
    (hh : (tensorMat u (transition O y)).IsHermitian) :
    PosAt (localLift O u) y ↔ (tensorMat u (transition O y)).PosDef := by
  have hp := mul_pos (multiplier_pos hy) (scale_pos (transition O y))
  constructor
  · intro h
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hh
    intro b hb
    obtain ⟨c,hc⟩ := transition_onto hy (WithLp.toLp 2 b)
    have hne : c ≠ 0 := fun he => hb (by simpa [he] using hc.symm)
    have hl := h c hne
    rw [localLift_form hy hu,hc] at hl
    simpa only [form,star_trivial,WithLp.ofLp_toLp] using pos_of_mul_pos_right hl hp.le
  intro hh a ha
  have hne : fderiv ℝ (transition O) y a ≠ 0 := (map_ne_zero_iff _ (transition_inj hy)).mpr ha
  rw [localLift_form hy hu]
  apply mul_pos hp
  simpa only [form,star_trivial] using hh.dotProduct_mulVec_pos
    (show (fderiv ℝ (transition O) y a).ofLp ≠ 0 by simpa)

end CapillaryCM.Round
