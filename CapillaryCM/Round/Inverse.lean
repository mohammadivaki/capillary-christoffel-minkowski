import CapillaryCM.Round.Chart

/-! # The inverse Gauss map and the support function -/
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

def normalInverse (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (p : E (n+1)) :=
  inverseNormal θ Γ ν (p - Real.cos θ • vertical n)

theorem lemma_2_1 (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) :
    BijOn ν Γ (directions n θ) ∧ InvOn (normalInverse θ Γ ν) ν Γ (directions n θ) ∧
    ContDiffOn ℝ ∞ ν Γ ∧ ContDiffOn ℝ ∞ (normalInverse θ Γ ν) (directions n θ) := by
  have hm : MapsTo (fun q => q - Real.cos θ • vertical n) (directions n θ) (unitCap n θ) :=
    fun q hq => translate_iff.mp (by rw [translate,sub_add_cancel]; exact hq)
  refine ⟨normal_bijective h hθ,⟨fun _ hq => inverse_left h hθ hq,fun q hq => ?_⟩,
    normal_smooth h,(Wide.inverse_smooth h hθ).comp (contDiffOn_id.sub contDiffOn_const) hm⟩
  rw [normalInverse,normal_inverse h hθ (hm hq),translate,sub_add_cancel]

def sphericalGradient (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) :=
  let x := project (translate θ q)
  let L := fderivWithin ℝ (σ ∘ modelPoint θ) (disk n (radius θ)) x
  fderiv ℝ stereo x ((scale x ^ 2)⁻¹ • (InnerProductSpace.toDual ℝ (E n)).symm L)

theorem grad_modelPoint (hθ : Angle θ) (hx : x ∈ disk n (radius θ))
    (hf : DifferentiableAt ℝ f x)
    (he : EqOn f (σ ∘ modelPoint θ) (disk n (radius θ))) :
    sphericalGradient θ σ (modelPoint θ x) =
      fderiv ℝ stereo x ((scale x ^ 2)⁻¹ • gradient f x) := by
  simp only [sphericalGradient,translate_model,project_stereo,
    disk_fderivWithin_eq (radius_pos hθ) hx hf he]
  rfl

theorem grad_pairing (x a : E n) (f : E n → ℝ) :
    ⟪fderiv ℝ stereo x ((scale x ^ 2)⁻¹ • gradient f x), fderiv ℝ stereo x a⟫ =
      fderiv ℝ f x a := by
  rw [← roundMetric,metric_eq,real_inner_smul_left,inner_gradient_left,
    mul_inv_cancel_left₀ (pow_ne_zero _ (scale_pos x).ne')]

theorem decompose (x : E n) (p : E (n+1)) {f : E n → ℝ}
    (hp : f x = ⟪p,stereo x⟫)
    (hd : ∀ a, fderiv ℝ f x a = ⟪p,fderiv ℝ stereo x a⟫) :
    p = fderiv ℝ stereo x ((scale x ^ 2)⁻¹ • gradient f x) + f x • stereo x := by
  let v := p - (fderiv ℝ stereo x ((scale x ^ 2)⁻¹ • gradient f x) + f x • stereo x)
  have hv : ⟪v,stereo x⟫ = 0 := by
    unfold v
    rw [inner_sub_left,inner_add_left,stereo_orthogonal,
      real_inner_smul_left,real_inner_self_eq_norm_sq,stereo_unit,one_pow,mul_one,zero_add,hp,sub_self]
  obtain ⟨b,hb⟩ := tangent_range (stereo_unit x) (stereo_rank x) (stereo_orthogonal x) hv
  have hz : ⟪v,fderiv ℝ stereo x b⟫ = 0 := by
    unfold v
    rw [inner_sub_left,inner_add_left,grad_pairing,hd,real_inner_smul_left,
      real_inner_comm (fderiv ℝ stereo x b) (stereo x),stereo_orthogonal,mul_zero,add_zero,sub_self]
  rw [hb] at hz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem lemma_2_2_position (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hq : q ∈ unitCap n θ) :
    inverseNormal θ Γ ν q =
      sphericalGradient θ (capSupport θ Γ ν) q + capSupport θ Γ ν q • translate θ q := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  obtain ⟨Y,hY⟩ := parametrization h hθ
  have he := patch_pull hY h hθ
  have hf := (patchSupport_smooth hY.smoothY).differentiable (by simp) x
  have hh : capSupport θ Γ ν (modelPoint θ x) = patchSupport Y x := (he hx).symm
  rw [patch_inverse hY h hθ hx,grad_modelPoint hθ hx hf he,hh,translate_model]
  exact decompose x (Y x) rfl (patchSupport_D (hY.diffY x) (fun a => (hY.orthogonal hx a).1))

theorem radial (x : E n) :
    fderiv ℝ stereo x x = (scale x - 1) • stereo x - vertical n := by
  rw [stereo_D,scale_D,real_inner_self_eq_norm_sq,stereo,vertical,← map_smul,← map_sub]
  congr 1
  ext1
  · simp only [Prod.fst_sub,Prod.smul_fst,sub_zero,smul_smul,← add_smul]
    congr 1
    linarith only [congrArg (fun t => scale x * t) (scale_mul x)]
  simp only [Prod.snd_sub,Prod.smul_snd,smul_eq_mul]
  linarith only [congrArg (fun t => scale x * t) (scale_mul x)]

theorem lemma_2_2_boundary (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) :
    CapillaryFunction θ (capSupport θ Γ ν) := by
  refine ⟨(support_smooth h hθ).of_le (by simp),?_⟩
  rintro q ⟨hq,hg⟩
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  obtain ⟨Y,hY⟩ := parametrization h hθ
  have he := patch_pull hY h hθ
  have hh : capSupport θ Γ ν (modelPoint θ x) = patchSupport Y x := (he hx).symm
  have ht := (model_rim hθ).mp hg
  have hc : scale x - 1 = Real.cos θ := by rw [scale_rim hθ ht,add_sub_cancel_left]
  have hz : ⟪Y x,vertical n⟫ = 0 := (floor_iff h hθ (hY.surface.mapsTo hx)).mpr
    (by rw [hY.normal x hx,stereo_height,hc])
  have hf := (patchSupport_smooth hY.smoothY).differentiable (by simp) x
  simp only [conormal,translate_model,project_stereo,disk_fderivWithin_eq (radius_pos hθ) hx hf he,
    stereoOblique,map_smul,smul_eq_mul]
  rw [patchSupport_D (hY.diffY x) (fun a => (hY.orthogonal hx a).1),
    radial,inner_sub_right,hz,sub_zero,real_inner_smul_right,hc,hh,patchSupport,
    Real.cot_eq_cos_div_sin,div_eq_inv_mul,mul_assoc]

end CapillaryCM.Round
