import CapillaryCM.Round.PrincipalFrame
import CapillaryCM.Round.Positive

/-! # The gradient estimate at an arbitrary contact angle -/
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

variable {p d : E (n+1)} {t M δ : ℝ}

def rhoSq (u : E n → ℝ) (x : E n) := ⟪contact u x,contact u x⟫

theorem rho_diff (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (rhoSq u) x :=
  (contact_diff hu).inner ℝ (contact_diff hu)

theorem rho_D (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    fderiv ℝ (rhoSq u) x a = 2 * ⟪fderiv ℝ (contact u) x a,contact u x⟫ := by
  unfold rhoSq
  rw [fderiv_inner_apply ℝ (contact_diff hu) (contact_diff hu),real_inner_comm (contact u x)]
  ring

theorem rho_decomposition (he : Represents θ σ u) (hθ : Angle θ)
    (hu : C2 (radius θ) u) (hx : x ∈ disk n (radius θ)) :
    rhoSq u x = σ (modelPoint θ x) ^ 2 + ‖sphericalGradient θ σ (modelPoint θ x)‖^2 := by
  have hh := he.contact_eq hθ hu hx
  rw [translate_model] at hh
  have ht := (eq_sub_of_add_eq hh.symm).symm
  rw [← ht,norm_sub_sq_real,real_inner_smul_right,contact_value,norm_smul,stereo_unit,mul_one,
    Real.norm_eq_abs,sq_abs,he.eq hx,rhoSq,real_inner_self_eq_norm_sq,rescale]
  ring

theorem rho_interior (hu : C2 R u) (hs : Strict R u) (hx : ‖x‖ < R)
    (hm : IsMaxOn (rhoSq u) (disk n R) x) :
    contact u x = rescale u x • stereo x := by
  have ht : IsLocalMax (rhoSq u) x := hm.isLocalMax (closedBall_mem_nhds_of_mem (by simpa using hx))
  have hh := mem_disk.mpr hx.le
  let a := (scale x ^ 2)⁻¹ • gradient (rescale u) x
  have he : contact u x = fderiv ℝ stereo x a + rescale u x • stereo x :=
    decompose x _ (contact_value u x).symm (contact_pairing (hu _ hh))
  have hd := rho_D (hu _ hh) a
  rw [ht.fderiv_eq_zero,he,inner_add_right,real_inner_smul_right,
    contact_orthogonal (hu _ hh),mul_zero,add_zero,contact_form (hu _ hh)] at hd
  have hz : a = 0 := by
    by_contra hn
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (mul_pos (scale_pos _) (hs x hh a hn))).ne hd
  rw [he,hz,map_zero,zero_add]

/-- Differentiating ρ² in a principal direction, as in Lemma 4.8. -/
theorem rho_principal (hu : ContDiffAt ℝ 2 u x) {l : ℝ} (ha : raisedForm u x a = l • a) :
    fderiv ℝ (rhoSq u) x a = 2 * l * fderiv ℝ (rescale u) x a := by
  rw [rho_D hu,contact_D hu]
  change 2 * ⟪fderiv ℝ stereo x (raisedForm u x a),contact u x⟫ = _
  rw [ha,map_smul,real_inner_smul_left,real_inner_comm (contact u x),← contact_pairing hu,mul_assoc]

theorem tangential_derivatives (hθ : Angle θ) (h : CapillaryFunction θ σ)
    (he : Represents θ σ u) (hu : C2 (radius θ) u) (hs : Strict (radius θ) u)
    (hx : ‖x‖ = radius θ) (hm : IsMaxOn (rhoSq u) (disk n (radius θ)) x) :
    ∃ B : OrthonormalBasis (RimIndex x) ℝ (rimSpace x),
      (∀ i j, roundMetric x (rimVector B i) (rimVector B j) = if i = j then 1 else 0) ∧
      ∀ i, fderiv ℝ (rescale u) x (rimVector B i) = 0 := by
  obtain ⟨B,l,hB⟩ := rim_principal_basis hθ h he hu hs hx
  refine ⟨B,rimVector_orthonormal B,fun i => ?_⟩
  have hc := hu x (mem_disk.mpr hx.le)
  have hd := rim_min (radius_pos hθ) (rho_diff hc).neg hx (rimVector_tangent B i)
    (fun _ hy => neg_le_neg (hm (mem_disk.mpr hy.le)))
  rw [fderiv_neg] at hd
  change -(fderiv ℝ (rhoSq u) x (rimVector B i)) = 0 at hd
  rw [neg_eq_zero,rho_principal hc (rimVector_principal (hB i).2)] at hd
  exact (mul_eq_zero.mp hd).resolve_left (mul_pos (by norm_num) (hB i).1).ne'

theorem rho_rim (hθ : Angle θ) (h : CapillaryFunction θ σ)
    (he : Represents θ σ u) (hu : C2 (radius θ) u) (hs : Strict (radius θ) u)
    (hx : ‖x‖ = radius θ) (hm : IsMaxOn (rhoSq u) (disk n (radius θ)) x)
    (hp : 0 < rescale u x) :
    ‖sphericalGradient θ σ (modelPoint θ x)‖ = |Real.cot θ| * rescale u x := by
  obtain ⟨B,_,hB⟩ := tangential_derivatives hθ h he hu hs hx hm
  have hd := hu.diff (mem_disk.mpr hx.le)
  have hn := (robin_rescale hθ hx hd).mpr (he.robin hθ hu h _ hx)
  have hf := cd2_diff (rescale_regular (hu x (mem_disk.mpr hx.le)))
  have ht : ‖fderiv ℝ stereo x (stereoOblique θ x)‖ = 1 := by
    have hh := conormal_unit hθ hx
    rw [roundMetric,real_inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
  rw [grad_modelPoint hθ (mem_disk.mpr hx.le) hf he,only_conormal hθ hx B hB,
    hn,map_smul,norm_smul,ht,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos hp]

/-- At the boundary maximum the Robin condition reduces ρ² to s² / sin² θ. -/
theorem rho_rim_sq (hθ : Angle θ) (h : CapillaryFunction θ σ)
    (he : Represents θ σ u) (hu : C2 (radius θ) u) (hs : Strict (radius θ) u)
    (hx : ‖x‖ = radius θ) (hm : IsMaxOn (rhoSq u) (disk n (radius θ)) x)
    (hp : 0 < rescale u x) :
    rhoSq u x = (rescale u x / Real.sin θ)^2 := by
  have ht := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hz := mem_disk.mpr hx.le
  rw [rho_decomposition he hθ hu hz,rho_rim hθ h he hu hs hx hm hp,
    mul_pow,sq_abs,Real.cot_eq_cos_div_sin,he.eq hz,← show rescale u x = scale x * u x from rfl]
  field_simp
  exact Real.sin_sq_add_cos_sq θ

theorem contact_norm_bound (hθ : Angle θ) (h : CapillaryFunction θ σ)
    (hσ : Represents θ σ u) (hu : C2 (radius θ) u) (hs : Strict (radius θ) u)
    (hb : ∀ x ∈ disk n (radius θ), 0 < rescale u x ∧ rescale u x ≤ M)
    (hx : x ∈ disk n (radius θ)) : ‖contact u x‖ ≤ M / Real.sin θ := by
  have hc : ContinuousOn (rhoSq u) (disk n (radius θ)) :=
    fun _ hy => (rho_diff (hu _ hy)).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hm⟩ := (disk_compact n _).exists_isMaxOn ⟨x,hx⟩ hc
  have hh : rhoSq u x ≤ rhoSq u y := hm hx
  unfold rhoSq at hh
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] at hh
  have ht := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  obtain ⟨hp,hl⟩ := hb y hy
  refine hh.trans ?_
  rcases (mem_disk.mp hy).lt_or_eq with hi|he
  · rw [rho_interior hu hs hi hm,norm_smul,stereo_unit,mul_one,Real.norm_of_nonneg hp.le,
      le_div_iff₀ ht]
    exact (mul_le_of_le_one_right hp.le (Real.sin_le_one _)).trans hl
  have hi := rho_rim_sq hθ h hσ hu hs he hm hp
  rw [rhoSq,real_inner_self_eq_norm_sq] at hi
  rw [(sq_eq_sq₀ (norm_nonneg _) (div_pos hp ht).le).mp hi]
  exact div_le_div_of_nonneg_right hl ht.le

theorem lemma_4_8 (hθ : Angle θ) (h : CapillarySurface θ Γ K ν)
    (hb : ∀ q ∈ unitCap n θ, 0 < capSupport θ Γ ν q ∧ capSupport θ Γ ν q ≤ M)
    (hq : q ∈ unitCap n θ) :
    ‖sphericalGradient θ (capSupport θ Γ ν) q‖ ≤ M / Real.sin θ := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ (lemma_2_2_boundary hθ h).regular
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  have hs := he.strict hθ h hc
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  refine le_trans ?_ (contact_norm_bound hθ (lemma_2_2_boundary hθ h) he hc hs ?_ hx)
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq (contact u x),
      ← rhoSq,rho_decomposition he hθ hc hx]
    exact le_add_of_nonneg_left (sq_nonneg _)
  intro z hz
  rw [show rescale u z = capSupport θ Γ ν (modelPoint θ z) from he hz]
  exact hb _ ((model_bijective n hθ).mapsTo hz)

end CapillaryCM.Round
