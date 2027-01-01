import CapillaryCM.Round.Mirror
import CapillaryCM.Center.Densities
import CapillaryCM.CapData

/-! # The capillary entropy and its center -/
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

variable {ψ j : ℝ → ℝ}

def jac (x : E n) := scale x ^ n

theorem scale_weight (n : ℕ) : Center.Weight (scale (n:=n)) :=
  ⟨(scale_smooth n).continuous,scale_pos,fun h => by rw [scale,scale,h]⟩

theorem jac_weight (n : ℕ) : Center.Weight (jac (n:=n)) :=
  ⟨(scale_smooth n).continuous.pow _,fun x => pow_pos (scale_pos x) _,
    fun h => congrArg (· ^ n) ((scale_weight n).radial h)⟩

theorem model_pair (θ : ℝ) (x z : E n) :
    ⟪modelPoint θ x,horizontal z⟫ = scale x * ⟪z,x⟫ := by
  rw [real_inner_comm,modelPoint,inner_sub_right,real_inner_smul_right,
    show ⟪horizontal z,vertical n⟫ = 0 from horizontal_ground z,mul_zero,sub_zero,
    horizontal,stereo_pair,zero_mul,add_zero]

def shifted (σ : E (n+1) → ℝ) (z : E n) (q : E (n+1)) :=
  σ q - ⟪q,horizontal z⟫

def entropy (θ : ℝ) (ψ : ℝ → ℝ) (σ : E (n+1) → ℝ) (z : E n) :=
  capIntegral θ (ψ ∘ shifted σ z)

def IsCenter (θ : ℝ) (j : ℝ → ℝ) (σ : E (n+1) → ℝ) (K : Solid (n+1)) (z : E n) :=
  z ∈ interior (sectionBase K) ∧ BalancedOnCap θ (j ∘ shifted σ z)

theorem Represents.shifted_eq (he : Represents θ σ u) (hx : x ∈ disk n (radius θ)) (z : E n) :
    shifted σ z (modelPoint θ x) = Center.value scale u z x := by
  rw [shifted,he.eq hx,model_pair,Center.value,Center.gap,mul_sub]

theorem Represents.positive (he : Represents θ σ u) (hθ : Angle θ)
    (hz : Center.Inside (radius θ) u z) (hq : q ∈ unitCap n θ) :
    0 < shifted σ z q := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  rw [he.shifted_eq hx]
  exact hz.pos (scale_weight n) hx

theorem Represents.positive_by_reflection (he : Represents θ σ u) (hn : 0 < n)
    (hθ : Nonobtuse θ) (hs : Supported (radius θ) u K)
    (hi : (interior (K : Set (E (n+1)))).Nonempty)
    (hz : z ∈ interior (sectionBase K)) (hq : q ∈ unitCap n θ) :
    0 < shifted σ z q := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ.angle).surjOn hq
  have hh := hs.strict_support hn hθ hi hz hx
  rw [shifted,sub_pos,model_pair,← show rescale u x = σ (modelPoint θ x) from he hx]
  simpa only [horizontal,stereo_pair,zero_mul,add_zero] using hh

theorem Represents.entropy_eq (he : Represents θ σ u) (hθ : Angle θ) (ψ : ℝ → ℝ) (z : E n) :
    entropy θ ψ σ z = Center.functional (radius θ) scale jac ψ u z := by
  rw [entropy,cap_integral hθ,Center.functional]
  refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
  rw [Function.comp_apply,he.shifted_eq hx,jac,mul_comm]

theorem Represents.moment_eq (he : Represents θ σ u) (hθ : Angle θ) (j : ℝ → ℝ) (z b : E n) :
    capIntegral θ (fun q => ⟪q,horizontal b⟫ * (j ∘ shifted σ z) q) =
      Center.moment (radius θ) scale jac j u z b := by
  rw [cap_integral hθ,Center.moment]
  refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
  rw [Function.comp_apply,he.shifted_eq hx,model_pair,Center.density,jac]
  ring

theorem Represents.balance (he : Represents θ σ u) (hθ : Angle θ)
    (hc : ContinuousOn (fun x => j (Center.value scale u z x)) (disk n (radius θ))) :
    BalancedOnCap θ (j ∘ shifted σ z) ↔
      ∀ b, Center.moment (radius θ) scale jac j u z b = 0 := by
  let f (x : E n) := j (Center.value scale u z x) * (scale x * jac x)
  have hh : ContinuousOn f (disk n (radius θ)) :=
    hc.mul (((scale_weight n).cont.mul (jac_weight n).cont).continuousOn)
  have ht (b : E n) : Center.moment (radius θ) scale jac j u z b =
      ∫ x in disk n (radius θ), ⟪b,x⟫ * f x := by
    refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x _ => ?_
    unfold Center.density f
    ring
  constructor
  · intro hm b
    rw [ht]
    exact moment_of_components hh (fun i => by rw [← ht,← he.moment_eq hθ]; exact hm _) b
  intro hm i
  rw [he.moment_eq hθ,hm]

theorem isCenter_iff (hθ : Nonobtuse θ) (he : Represents θ σ u)
    (hs : sectionBase K = Center.base (radius θ) u) (hc : Center.Support (radius θ) u)
    (hj : Center.Increasing j) :
    IsCenter θ j σ K z ↔ Center.Centered (radius θ) scale jac j u z := by
  rw [IsCenter,Center.Centered,hs,
    ← Center.inside_iff hc.cont (hc.zero (radius_pos hθ.angle))]
  refine and_congr_right (fun hz => he.balance hθ.angle ?_)
  exact hj.cont.comp (Center.cont_value_at (scale_weight n) hc.cont z).continuousOn
    (fun _ hx => hz.pos (scale_weight n) hx)

theorem unique_center (hθ : Nonobtuse θ) (he : Represents θ σ u)
    (hs : sectionBase K = Center.base (radius θ) u) (hc : Center.Support (radius θ) u)
    (hψ : Center.Admissible ψ) :
    ∃! z, IsCenter θ (deriv ψ) σ K z := by
  simp_rw [isCenter_iff hθ he hs hc hψ.derivatives.1]
  exact Center.unique_admissible (radius_pos hθ.angle) (scale_weight n) (jac_weight n) hψ hc

theorem center_minimizes (hn : 0 < n) (hθ : Nonobtuse θ) (he : Represents θ σ u)
    (hb : Supported (radius θ) u K) (hi : (interior (K : Set (E (n+1)))).Nonempty)
    (hc : Center.Support (radius θ) u)
    (hψ : Center.Admissible ψ) (hz : IsCenter θ (deriv ψ) σ K z) :
    (∀ q ∈ unitCap n θ, 0 < shifted σ z q) ∧
    ∀ y ∈ interior (sectionBase K), y ≠ z → entropy θ ψ σ z < entropy θ ψ σ y := by
  have hs := hb.base_eq hn hθ
  have hh := (isCenter_iff hθ he hs hc hψ.derivatives.1).mp hz
  refine ⟨fun _ hq => he.positive_by_reflection hn hθ hb hi hz.1 hq,fun y hy hne => ?_⟩
  rw [he.entropy_eq hθ.angle,he.entropy_eq hθ.angle]
  rw [hs,← Center.inside_iff hc.cont (hc.zero (radius_pos hθ.angle))] at hy
  exact Center.Centered.strict_min (radius_pos hθ.angle) (scale_weight n) (jac_weight n)
    hψ hc.cont hh hy hne.symm

theorem lemma_4_3 (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hψ : Center.Admissible ψ) :
    (∃! z, IsCenter θ (deriv ψ) (capSupport θ Γ ν) K z) ∧
    ∀ z, IsCenter θ (deriv ψ) (capSupport θ Γ ν) K z →
      (∀ q ∈ unitCap n θ, 0 < shifted (capSupport θ Γ ν) z q) ∧
      ∀ y ∈ interior (sectionBase K), y ≠ z →
        entropy θ ψ (capSupport θ Γ ν) z < entropy θ ψ (capSupport θ Γ ν) y := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hs := he.supported hθ.angle h (fun _ _ => hu.contDiffAt)
  have hc := hs.centered_support hθ hu.continuous h.interior
  exact ⟨unique_center hθ he (hs.base_eq hn hθ) hc hψ,
    fun _ hz => center_minimizes hn hθ he hs h.interior hc hψ hz⟩

theorem shifted_zero (σ : E (n+1) → ℝ) : shifted σ 0 = σ := by
  have hh : horizontal (0:E n) = 0 := (ambient n).map_zero
  funext q
  rw [shifted,hh,inner_zero_right,sub_zero]

theorem steiner_pos (hn : 0 < n) (hθ : Nonobtuse θ) (h : CapillarySurface θ Γ K ν)
    (hb : BalancedOnCap θ (capSupport θ Γ ν)) (hq : q ∈ unitCap n θ) :
    0 < capSupport θ Γ ν q := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ.angle (lemma_2_2_boundary hθ.angle h).regular
  have hs := he.supported hθ.angle h (fun _ _ => hu.contDiffAt)
  have hc := hs.centered_support hθ hu.continuous h.interior
  have hm := (he.balance (j:=id) (z:=0) hθ.angle
    (Center.cont_value_at (scale_weight n) hc.cont 0).continuousOn).mp (by
      simpa [shifted_zero] using hb)
  have hψ : Center.Admissible (fun r : ℝ => r^2) := Or.inl rfl
  obtain ⟨⟨y,hy,_⟩,hmin⟩ := lemma_4_3 hn hθ h hψ
  have hh := (isCenter_iff hθ he (hs.base_eq hn hθ) hc hψ.derivatives.1).mp hy
  have hid : Center.Centered (radius θ) scale jac id u y :=
    (Center.centered_scale (scale_weight n) (ψ:=fun r : ℝ => r^2) (c:=2)
      (by norm_num) (fun t _ => by simp)).mp hh
  have hz := Center.square_unique_anywhere (radius_pos hθ.angle) (scale_weight n) (jac_weight n)
    hc.cont hid.2 hm
  simpa [hz,shifted_zero] using (hmin y hy).1 q hq

end CapillaryCM.Round
