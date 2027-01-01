import CapillaryCM.Rank.Boundary

/-! # Projective coordinates on a geodesic ball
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

def transition (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (y : E n) := project (O (direction y))

def chartRegion (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) :=
  {y : E n | -1 < ⟪O (direction y),vertical n⟫}

def components (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) : Space n →L[ℝ] Space n :=
  (ambient n).symm.toContinuousLinearMap.comp
    (O.toContinuousLinearEquiv.toContinuousLinearMap.comp (ambient n).toContinuousLinearMap)

def multiplier (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (y : E n) := w y + (components O (y,1)).2

def localLift (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (u : E n → ℝ) (y : E n) :=
  multiplier O y * u (transition O y)

theorem chartRegion_open (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) : IsOpen (chartRegion O) :=
  isOpen_lt continuous_const ((O.continuous.comp (direction_cont n)).inner continuous_const)

theorem transition_eq (hy : y ∈ chartRegion O) : stereo (transition O y) = O (direction y) :=
  stereo_project ((O.norm_map _).trans (direction_unit y)) hy

theorem transition_cd (hy : y ∈ chartRegion O) : ContDiffAt ℝ ∞ (transition O) y := by
  have hh := project_smooth (transition O y)
  rw [transition_eq hy] at hh
  exact hh.comp y (O.toContinuousLinearEquiv.contDiff.comp (direction_smooth n)).contDiffAt

theorem multiplier_cd (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) : ContDiff ℝ ∞ (multiplier O) :=
  w_smooth.add ((components O).contDiff.comp (contDiff_id.prodMk contDiff_const)).snd

theorem localLift_cd {m : WithTop ℕ∞} (hy : y ∈ chartRegion O) (hm : m ≤ ∞)
    (hu : ContDiffAt ℝ m u (transition O y)) : ContDiffAt ℝ m (localLift O u) y :=
  ((multiplier_cd O).contDiffAt.of_le hm).mul (hu.comp y ((transition_cd hy).of_le hm))

theorem components_formula (hy : y ∈ chartRegion O) :
    components O (y,1) =
      w y • (scale (transition O y) • transition O y,scale (transition O y) - 1) := by
  have he := congrArg (fun z => (ambient n).symm (w y • z)) (transition_eq hy)
  rw [← map_smul O,direction_smul,stereo,map_smul,
    ContinuousLinearEquiv.symm_apply_apply] at he
  exact he.symm

theorem multiplier_eq (hy : y ∈ chartRegion O) :
    multiplier O y = w y * scale (transition O y) := by
  simp only [multiplier,components_formula hy,Prod.smul_snd,smul_eq_mul]
  ring

theorem multiplier_pos (hy : y ∈ chartRegion O) : 0 < multiplier O y :=
  (mul_pos (w_pos _) (scale_pos _)).trans_eq (multiplier_eq hy).symm

theorem multiplier_transition (hy : y ∈ chartRegion O) :
    multiplier O y • transition O y = (components O (y,1)).1 := by
  rw [multiplier_eq hy,components_formula hy,Prod.smul_fst,smul_smul]

theorem components_affine (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (y : E n) :
    components O (y,1) = components O (0,1) +
      ((components O).comp (ContinuousLinearMap.inl ℝ (E n) ℝ)) y := by
  change _ = _ + components O (y,0)
  rw [← map_add]
  simp

theorem multiplier_D2 (O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (y : E n) :
    D2 (multiplier O) y = D2 w y := by
  let L := (ContinuousLinearMap.snd ℝ (E n) ℝ).comp
    ((components O).comp (ContinuousLinearMap.inl ℝ (E n) ℝ))
  have he : multiplier O = w + fun z => (components O (0,1)).2 + L z := by
    funext z
    rw [multiplier,components_affine,Pi.add_apply,Prod.snd_add]
    rfl
  rw [he,D2_add (w_cd2 y) (contDiffAt_const.add L.contDiff.contDiffAt),
    D2_affine,add_zero]

theorem transition_affine (hy : y ∈ chartRegion O) :
    D2V (fun z => multiplier O z • transition O z) y = 0 := by
  let L := (ContinuousLinearMap.fst ℝ (E n) ℝ).comp
    ((components O).comp (ContinuousLinearMap.inl ℝ (E n) ℝ))
  have he : (fun z => multiplier O z • transition O z) =ᶠ[𝓝 y]
      fun z => (components O (0,1)).1 + L z := by
    filter_upwards [(chartRegion_open O).mem_nhds hy] with z hz
    rw [multiplier_transition hz,components_affine,Prod.fst_add]
    rfl
  rw [D2V_congr he,D2V_affine]

end CapillaryCM.Round
