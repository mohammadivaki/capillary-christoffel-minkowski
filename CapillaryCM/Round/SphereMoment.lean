import CapillaryCM.Round.SphereMeasure
import CapillaryCM.Round.Center

/-! # The moment of the reflected body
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

variable {p d : E (n+1)} {t M δ : ℝ}

open Double (mirror mirror_apply unionSet reflected)

def linearMoment (K : Solid (n+1)) (d p : E (n+1)) := ⟪p,d⟫ * K.innerSupportFun p

theorem linearMoment_cont (K : Solid (n+1)) (d : E (n+1)) :
    Continuous (linearMoment K d) :=
  (continuous_id.inner continuous_const).mul K.lipschitzWith_innerSupportFun.continuous

theorem Supported.horizontal_moment (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) (hu : Continuous u) (he : Represents θ σ u) (hb : BalancedOnCap θ σ)
    (b : E n) :
    (∫ p in directions n θ, linearMoment (reflected K) (horizontal b) p ∂μHE[n]) = 0 := by
  have hm := (he.balance (j:=id) (z:=0) hθ.angle
    (Center.cont_value_at (scale_weight n) hu 0).continuousOn).mp (by
      simpa [shifted_zero] using hb) b
  rw [← he.moment_eq hθ.angle,shifted_zero,Function.id_comp,capIntegral] at hm
  have hi : Isometry (translate (n:=n) θ) := isometry_add_right _
  rw [← (translated_bijective n θ).image_eq,hausdorff_image hi]
  refine Eq.trans (setIntegral_congr_fun (unitCap_compact n hθ.angle).measurableSet ?_) hm
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ.angle).surjOn hq
  have hv := hθ.cos.trans ((stereo_region hθ.angle).mpr hx).2
  change linearMoment (reflected K) (horizontal b) (translate θ (modelPoint θ x)) =
    ⟪modelPoint θ x,horizontal b⟫ * σ (modelPoint θ x)
  rw [linearMoment,translate_model,(hs.doubled hn hθ).upper_support hs.upper hv,
    hs.support_eq hx,he.eq hx,rescale]
  rw [modelPoint,inner_sub_left,real_inner_smul_left,real_inner_comm (horizontal b) (vertical n),
    show ⟪horizontal b,vertical n⟫ = 0 from vertical_component _,mul_zero,sub_zero]

theorem Doubled.horizontal_identity (hd : Doubled K) (hn : 0 < n) (hθ : Nonobtuse θ)
    (b : E n)
    (hu : (∫ p in directions n θ, linearMoment (reflected K) (horizontal b) p ∂μHE[n]) = 0) :
    (∫ p in sphere 0 1, linearMoment (reflected K) (horizontal b) p ∂μHE[n]) =
      ∫ p in middle n θ, linearMoment (reflected K) (horizontal b) p ∂μHE[n] := by
  rw [split_sphere hn hθ (linearMoment_cont _ _),hu,zero_add,lowerCap,
    hausdorff_image (flip n).isometry]
  have he (p : E (n+1)) :
      linearMoment (reflected K) (horizontal b) (flip n p) =
      linearMoment (reflected K) (horizontal b) p := by
    rw [linearMoment,linearMoment,flip_pair,flip_horizontal,hd.reflect_support]
  simp_rw [he,hu,zero_add]

theorem Doubled.vertical_moment (hd : Doubled K) :
    (∫ p in sphere 0 1, linearMoment (reflected K) (vertical n) p ∂μHE[n]) = 0 := by
  have he := hausdorff_image (flip n).isometry (sphere 0 1)
    (linearMoment (reflected K) (vertical n))
  rw [sphere_image] at he
  have hh (p : E (n+1)) : linearMoment (reflected K) (vertical n) (flip n p) =
      -linearMoment (reflected K) (vertical n) p := by
    rw [linearMoment,linearMoment,flip_height,hd.reflect_support,neg_mul]
  simp_rw [hh,integral_neg] at he
  exact eq_zero_of_neg_eq he.symm

theorem Supported.middle_zero (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) (ha : ∀ a ∈ sectionBase K, -a ∈ sectionBase K) (b : E n) :
    (∫ p in middle n θ, linearMoment (reflected K) (horizontal b) p ∂μHE[n]) = 0 := by
  let L := (flip n).trans (LinearIsometryEquiv.neg ℝ)
  have he : L '' middle n θ = middle n θ := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact neg_middle (flip_middle hq)
    · intro hp
      refine ⟨-flip n p,neg_middle (flip_middle hp),?_⟩
      change -flip n (-flip n p) = p
      rw [map_neg,neg_neg,flip_invol]
  let F := linearMoment (reflected K) (horizontal b)
  have hh := hausdorff_image L.isometry (middle n θ) F
  rw [he] at hh
  have hi : (∫ p in middle n θ, F (L p) ∂μHE[n]) = ∫ p in middle n θ, -F p ∂μHE[n] := by
    refine setIntegral_congr_fun (middle_measurable n hθ.angle) fun p hp => ?_
    change linearMoment _ _ (-flip n p) = -linearMoment _ _ p
    rw [linearMoment,linearMoment,inner_neg_left,flip_pair,flip_horizontal,neg_mul,
      hs.middle_symmetry hn hθ ha hp]
  rw [hi,integral_neg] at hh
  exact eq_zero_of_neg_eq hh.symm

theorem Supported.zero_moment (hs : Supported (radius θ) u K) (hn : 0 < n)
    (hθ : Nonobtuse θ) (hu : Continuous u) (he : Represents θ σ u) (hb : BalancedOnCap θ σ)
    (ha : ∀ a ∈ sectionBase K, -a ∈ sectionBase K) (p : E (n+1)) :
    (∫ q in sphere 0 1, linearMoment (reflected K) p q ∂μHE[n]) = 0 := by
  obtain ⟨⟨b,t⟩,rfl⟩ := (ambient n).surjective p
  have hd := hs.doubled hn hθ
  have hm := hd.horizontal_identity hn hθ b (hs.horizontal_moment hn hθ hu he hb b)
  have hh : linearMoment (reflected K) (ambient n (b,t)) = fun q =>
      linearMoment (reflected K) (horizontal b) q + t * linearMoment (reflected K) (vertical n) q := by
    funext q
    have hr : ambient n (b,t) = horizontal b + t • vertical n := by
      simp [horizontal,vertical,← map_smul,← map_add]
    rw [hr,linearMoment,linearMoment,linearMoment,inner_add_right,real_inner_smul_right]
    ring
  rw [hh,integral_add (sphere_integrable (linearMoment_cont _ _))
    ((sphere_integrable (linearMoment_cont _ _)).const_mul t),hm,hs.middle_zero hn hθ ha b,
    integral_const_mul,hd.vertical_moment,mul_zero,zero_add]

end CapillaryCM.Round
