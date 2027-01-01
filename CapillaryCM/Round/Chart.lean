import CapillaryCM.Round.Connection

/-! # Definition 2.3 and Lemma 2.4 for arbitrary contact angle -/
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

def tensor (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) (a b : E n) :=
  roundTauWithin (radius θ) (σ ∘ modelPoint θ) (project (translate θ q)) a b

def conormal (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) :=
  let x := project (translate θ q)
  fderivWithin ℝ (σ ∘ modelPoint θ) (disk n (radius θ)) x (stereoOblique θ x)

def hessian (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) (a b : E n) :=
  tensor θ σ q a b - σ q * roundMetric (project (translate θ q)) a b

structure CapillaryFunction (θ : ℝ) (σ : E (n+1) → ℝ) : Prop where
  regular : ContDiffOn ℝ 2 σ (unitCap n θ)
  boundary : ∀ q ∈ unitCap n θ ∩ ground n, conormal θ σ q = Real.cot θ * σ q

def Represents (θ : ℝ) (σ : E (n+1) → ℝ) (u : E n → ℝ) :=
  EqOn (rescale u) (σ ∘ modelPoint θ) (disk n (radius θ))

theorem Represents.eq (h : Represents θ σ u) (hx : x ∈ disk n (radius θ)) :
    σ (modelPoint θ x) = scale x * u x := (h hx).symm

theorem Represents.extend {m : ℕ∞} (hθ : Angle θ)
    (hs : ContDiffOn ℝ m σ (unitCap n θ)) :
    ∃ u, ContDiff ℝ m u ∧ Represents θ σ u := by
  have hc : ContDiffOn ℝ m (fun x => σ (modelPoint θ x) / scale x) (disk n (radius θ)) :=
    (hs.comp ((Wide.model_smooth n θ).of_le (show (m:WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn
      (model_bijective n hθ).mapsTo).div ((scale_smooth n).of_le (show (m:WithTop ℕ∞) ≤ ∞ by simp)).contDiffOn
      (fun x _ => (scale_pos x).ne')
  obtain ⟨u,hu,he⟩ := extend_disk (radius_pos hθ) hc
  refine ⟨u,hu,fun x hx => ?_⟩
  rw [rescale,he hx,Function.comp_apply,mul_div_cancel₀ _ (scale_pos x).ne']

theorem rescale_regular (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 2 (rescale u) x :=
  ((scale_smooth n).contDiffAt.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).mul hu

theorem model_rim (hθ : Angle θ) :
    modelPoint θ x ∈ ground n ↔ ‖x‖ = radius θ := by
  have ht := translated_height θ (modelPoint θ x)
  rw [translate_model,stereo_height] at ht
  change ⟪modelPoint θ x,vertical n⟫ = 0 ↔ _
  constructor
  · intro hx
    have hp : 0 < 1+Real.cos θ := by linarith [hθ.lower]
    have he := scale_mul x
    rw [show scale x = 1+Real.cos θ by linarith] at he
    rw [← sq_eq_sq₀ (norm_nonneg _) (radius_pos hθ).le,radius_sq hθ,eq_div_iff hp.ne']
    linarith
  intro hx
  linarith [scale_rim hθ hx]

theorem Represents.tensor_eq (he : Represents θ σ u) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hx : x ∈ disk n (radius θ)) (a b : E n) :
    tensor θ σ (modelPoint θ x) a b =
      scale x * (D2 u x a b + scale x * height u x * ⟪a,b⟫) := by
  rw [tensor,translate_model,project_stereo,
    roundTauWithin_eq (radius_pos hθ) hx (fun y hy => rescale_regular (hu y hy)) he,
    tau_rescale (hu x hx)]

theorem Represents.boundary_iff (he : Represents θ σ u) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hx : ‖x‖ = radius θ) :
    conormal θ σ (modelPoint θ x) = Real.cot θ * σ (modelPoint θ x) ↔
      fderiv ℝ u x x = u x := by
  have hm := mem_disk.mpr hx.le
  simp only [conormal,translate_model,project_stereo,
    disk_fderivWithin_eq (radius_pos hθ) hm (cd2_diff (rescale_regular (hu x hm))) he]
  change _ = _ * (σ ∘ modelPoint θ) x ↔ _
  rw [← he hm,robin_rescale hθ hx (hu.diff hm)]

theorem Represents.robin (he : Represents θ σ u) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hs : CapillaryFunction θ σ) : Robin (radius θ) u :=
  fun _ hx => (he.boundary_iff hθ hu hx).mp (hs.boundary _
    ⟨(model_bijective n hθ).mapsTo (mem_disk.mpr hx.le),(model_rim hθ).mpr hx⟩)

theorem conormal_unit (hθ : Angle θ) (hx : ‖x‖ = radius θ) :
    roundMetric x (stereoOblique θ x) (stereoOblique θ x) = 1 := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [metric_eq,real_inner_self_eq_norm_sq,stereoOblique,norm_smul,
    Real.norm_of_nonneg (by positivity),hx,← mul_pow,mul_left_comm,rim_sin hθ hx,
    inv_mul_cancel₀ hs.ne',one_pow]

theorem conormal_orthogonal (_hθ : Angle θ) (ha : ⟪x,a⟫ = 0) :
    roundMetric x a (stereoOblique θ x) = 0 := by
  rw [metric_eq,stereoOblique,real_inner_smul_right,real_inner_comm x a,ha,mul_zero,mul_zero]

theorem lemma_2_4 (hθ : Angle θ) (h : CapillaryFunction θ σ)
    (hx : ‖x‖ = radius θ) (ha : ⟪x,a⟫ = 0) :
    hessian θ σ (modelPoint θ x) a (stereoOblique θ x) = 0 := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ h.regular
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  have hr := he.robin hθ hc h
  have hm := mem_disk.mpr hx.le
  rw [hessian,he.tensor_eq hθ hc hm,translate_model,project_stereo,
    conormal_orthogonal hθ ha,height_boundary hr hx,stereoOblique,map_smul,
    robin_cross (radius_pos hθ) (hu.contDiffAt) hr hx ha]
  simp

end CapillaryCM.Round
