import CapillaryCM.Round.Comparison
import CapillaryCM.ChouWang

/-! # The second fundamental form of the boundary and Lemma 4.1 -/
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

theorem Supported.contact_base (h : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) :
    Contact (radius θ) (sectionBase K) (gradient u) := by
  rw [h.base_eq hn hθ]
  have hr := radius_pos hθ.angle
  have hm (x : E n) (hx : ‖x‖ = radius θ) :
      gradient u x ∈ Center.base (radius θ) u := by
    have hh := h.projection hθ (h.mem (mem_disk.mpr hx.le))
    simpa [foot,altitude,height_boundary h.robin hx] using hh
  refine ⟨hm,fun x hx p hp => ?_,fun p hp x hx => ?_⟩
  · rw [inner_gradient_left,h.robin _ hx]
    exact hp _ (mem_disk.mpr hx.le)
  obtain ⟨a,ha,he⟩ := unit_multiple hn x
  have hy : ‖radius θ • a‖ = radius θ := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,ha,mul_one]
  have hh := hp _ hy
  rw [real_inner_smul_right,real_inner_smul_right,mul_le_mul_iff_right₀ hr] at hh
  refine le_trans ?_ (hm _ hy _ hx)
  conv => lhs; rhs; rw [← he]
  conv => rhs; rhs; rw [← he]
  rw [real_inner_smul_right,real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

theorem contact_tangential (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x) (hr : Robin R u)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) :
    fderiv ℝ (contact u) x a = horizontal (fderiv ℝ (gradient u) x a) := by
  have he : altitude u x = 0 := by rw [altitude,height_boundary hr hx,mul_zero]
  have ht : ⟪x,fderiv ℝ (gradient u) x a⟫ = 0 := by
    rw [real_inner_comm,grad_pair hu,robin_cross hR hu hr hx ha]
  rw [contact_D hu,formMap_apply,he,zero_smul,add_zero,stereo_D,scale_D,real_inner_smul_right,ht,
    mul_zero,mul_zero,zero_smul,add_zero,smul_inv_smul₀ (scale_pos x).ne',horizontal]

/-- The outer normal of the base at the boundary point with parameter x is
x/R. Its derivative in a tangent direction b is b/R. -/
def baseII (R : ℝ) (u : E n → ℝ) (x a b : E n) :=
  ⟪fderiv ℝ (gradient u) x a,R⁻¹ • b⟫

theorem second_fundamental_forms (hθ : Angle θ) (hu : ContDiffAt ℝ 2 u x)
    (hr : Robin (radius θ) u) (hx : ‖x‖ = radius θ)
    (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) :
    ⟪fderiv ℝ (contact u) x a,fderiv ℝ stereo x b⟫ =
      Real.sin θ * baseII (radius θ) u x a b := by
  rw [contact_tangential (radius_pos hθ) hu hr hx ha,stereo_D,scale_D,hb,mul_zero,zero_smul,
    add_zero,horizontal,ambient_inner,dot,baseII]
  simp only [real_inner_smul_right,zero_mul,add_zero]
  rw [← rim_sin hθ hx]
  field_simp [(radius_pos hθ).ne']

theorem Represents.base_derivative (he : Represents θ (capSupport θ Γ ν) u)
    (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν) (hu : C2 (radius θ) u)
    (hM : 0 < M) (hb : RadiusBound Γ ν M) :
    TangentBound (radius θ) (M * Real.sin θ / radius θ) (gradient u) := by
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hc := hu x hm
  have hr := (he.supported hθ.angle h hu).robin
  refine ⟨grad_diff hc,fun a ha => ?_⟩
  have hh := he.curvature_bound hθ.angle h hu hM hb hm a
  rw [second_fundamental_forms hθ.angle hc hr hx ha ha,
    contact_tangential (radius_pos hθ.angle) hc hr hx ha,horizontal,ambient_norm_sq,
    baseII,real_inner_smul_right] at hh
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at hh
  let v := fderiv ℝ (gradient u) x a
  have hs := hθ.sin
  have ht := radius_pos hθ.angle
  by_cases hv : v = 0
  · rw [show fderiv ℝ (gradient u) x a = 0 from hv,norm_zero]
    positivity
  have hl := (inv_mul_le_iff₀ hM).mp hh
  have hi := mul_le_mul_of_nonneg_left (real_inner_le_norm v a)
    (show 0 ≤ M * Real.sin θ * (radius θ)⁻¹ by positivity)
  change ‖v‖ ≤ _
  apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hv)).mp
  rw [div_eq_mul_inv]
  change ‖v‖^2 ≤ M * (Real.sin θ * ((radius θ)⁻¹ * ⟪v,a⟫)) at hl
  linarith only [hi,hl]

theorem lemma_4_1 (hn : 2 ≤ n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hM : 0 < M) (hb : RadiusBound Γ ν M) :
    outerRadius (sectionBase K) ^ 2 / innerRadius (sectionBase K) ≤ 128 * Real.sin θ * M := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  have hs := he.supported hθ.angle h hc
  have hd := he.base_derivative hθ h hc hM hb
  have hi := hs.centered_support hθ hu.continuous h.interior
  obtain ⟨z,hz⟩ := hi.interior
  have hr := radius_pos hθ.angle
  have ht := hθ.sin
  have hh := hs.base_eq (by omega) hθ
  refine (chou_wang hn hr (by positivity) (hs.contact_base (by omega) hθ) hd ?_ ?_).trans_eq ?_
  · rw [hh]
    exact Center.base_compact hr hc.cont
  · rw [hh]
    exact ⟨_,hz.mem⟩
  field_simp

end CapillaryCM.Round
