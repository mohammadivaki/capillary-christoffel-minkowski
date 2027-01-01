import CapillaryCM.Round.Approximation
import CapillaryCM.Round.Center

/-! # The two support functions at the Hausdorff limit -/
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

theorem section_eq (hθ : Nonobtuse θ) (hu : C2 (radius θ) u) (hp : Positive (radius θ) u) :
    sectionBase (body θ u) = Center.base (radius θ) u := by
  ext y
  change ambient n (y,0) ∈ body θ u ↔ ∀ x ∈ disk n (radius θ), ⟪y,x⟫ ≤ u x
  rw [mem_body hθ hu hp]
  simp only [Wulff,mem_ofPred_eq,vertical_component,le_refl,true_and,stereo_pair,zero_mul,add_zero,
    rescale]
  exact forall_congr' fun x => forall_congr' fun _ => mul_le_mul_iff_right₀ (scale_pos x)

theorem Supported.base_support (hθ : Nonobtuse θ) (hu : C2 (radius θ) u)
    (hp : Positive (radius θ) u) (hs : Supported (radius θ) u K) (ha : ‖a‖ = 1) :
    (weakBase (radius θ) u).innerSupportFun a =
      K.innerSupportFun (ambient n (Real.sin θ • a,Real.cos θ)) / Real.sin θ := by
  let x := radius θ • a
  have hx : ‖x‖ = radius θ := by
    unfold x
    rw [norm_smul,ha,mul_one,Real.norm_of_nonneg (radius_pos hθ.angle).le]
  have hm := mem_disk.mpr hx.le
  have he : altitude u x = 0 := by rw [altitude,height_boundary hs.robin hx,mul_zero]
  have ht : foot u x ∈ weakBase (radius θ) u := by
    change foot u x ∈ (weakBase (radius θ) u : Set (E n))
    rw [weakBase_set (radius_pos hθ.angle) hu hp]
    exact hs.projection hθ (hs.mem hm)
  rw [← rim_stereo hθ.angle ha,hs.support_eq hm]
  have hh : ⟪foot u x,a⟫ = rescale u x / Real.sin θ := by
    apply (eq_div_iff hθ.sin.ne').mpr
    have hl := contact_value u x
    rw [contact,stereo_pair,he,zero_mul,add_zero] at hl
    rw [← hl,← rim_sin hθ.angle hx,show ⟪foot u x,x⟫ = radius θ * ⟪foot u x,a⟫ from
      real_inner_smul_right _ _ _]
    ring
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun p hp' => ?_)
    (hh.symm.le.trans (ConvexBody.inner_le_innerSupportFun _ ht))
  change p ∈ (weakBase (radius θ) u : Set (E n)) at hp'
  rw [weakBase_set (radius_pos hθ.angle) hu hp] at hp'
  have hl := hp' x hm
  rw [show ⟪p,x⟫ = radius θ * ⟪p,a⟫ from real_inner_smul_right _ _ _] at hl
  rw [le_div_iff₀ hθ.sin,← rim_sin hθ.angle hx,rescale]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl (scale_pos _).le)

theorem Approximation.base_limit (h : Approximation (radius θ) v u) (hθ : Nonobtuse θ)
    (ha : ‖a‖ = 1) :
    (weakBase (radius θ) u).innerSupportFun a =
      (body θ u).innerSupportFun (ambient n (Real.sin θ • a,Real.cos θ)) / Real.sin θ := by
  have hd : ‖ambient n (Real.sin θ • a,Real.cos θ)‖ = 1 := by
    rw [← rim_stereo hθ.angle ha,stereo_unit]
  obtain ⟨hl,hr⟩ := h.hausdorff hθ
  apply tendsto_nhds_unique (support_tendsto hr ha.le)
  exact ((support_tendsto hl hd.le).div_const (Real.sin θ)).congr'
    (left_of_one.mono fun t ht =>
      (Supported.base_support hθ (h.regular t) (h.positive ht) (h.supported hθ ht) ha).symm)

theorem Approximation.base_positive (h : Approximation (radius θ) v u) (hθ : Nonobtuse θ)
    (ha : ‖a‖ = 1) : 0 < (weakBase (radius θ) u).innerSupportFun a := by
  have hx : radius θ • a ∈ disk n (radius θ) := mem_disk.mpr (by
    rw [norm_smul,ha,mul_one,Real.norm_of_nonneg (radius_pos hθ.angle).le])
  rw [h.base_limit hθ ha,← rim_stereo hθ.angle ha,h.cap_limit hθ hx]
  exact div_pos (mul_pos (scale_pos _) (h.pos _ hx)) hθ.sin

theorem Approximation.rim_limit (h : Approximation (radius θ) v u) (hθ : Nonobtuse θ)
    (hx : ‖x‖ = radius θ) :
    (weakBase (radius θ) u).innerSupportFun x = u x := by
  let a := NormedSpace.normalize x
  have hr := radius_pos hθ.angle
  have ha : ‖a‖ = 1 := NormedSpace.norm_normalize (norm_ne_zero_iff.mp (hx.trans_ne hr.ne'))
  have he : radius θ • a = x := by rw [← hx]; exact NormedSpace.norm_smul_normalize x
  conv => lhs; arg 2; rw [← he]
  rw [ConvexBody.innerSupportFun_smul_of_nonneg _ _ hr.le,h.base_limit hθ ha,
    ← rim_stereo hθ.angle ha,he,h.cap_limit hθ (mem_disk.mpr hx.le),rescale,
    ← mul_div_assoc,div_eq_iff hθ.sin.ne',← rim_sin hθ.angle hx]
  ring

theorem interior_of_positive_support {m : ℕ} {L : Solid m}
    (hp : ∀ a : E m, ‖a‖ = 1 → 0 < L.innerSupportFun a) :
    (0:E m) ∈ interior (L : Set (E m)) := by
  obtain ⟨δ,hδ,hl⟩ := compact_positive (isCompact_sphere _ _)
    L.lipschitzWith_innerSupportFun.continuous.continuousOn
    (fun _ ha => hp _ (mem_sphere_zero_iff_norm.mp ha))
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds _ hδ) (fun p hp => mem_of_unit_support ?_)
  intro d hd
  rw [mem_ball,dist_zero_right] at hp
  exact (real_inner_le_norm p d).trans (by
    rw [hd,mul_one]
    exact hp.le.trans (hl _ (mem_sphere_zero_iff_norm.mpr hd)))

theorem Approximation.base_interior (h : Approximation (radius θ) v u) (hθ : Nonobtuse θ) :
    (0:E n) ∈ interior (sectionBase (body θ u)) := by
  rw [section_eq hθ h.reg h.pos,← weakBase_set (radius_pos hθ.angle) h.reg h.pos]
  exact interior_of_positive_support fun _ ha => h.base_positive hθ ha

/-- At the limit we may choose any point in the exposed face. -/
theorem Approximation.center_support (h : Approximation (radius θ) v u)
    (hθ : Nonobtuse θ) (hc : Continuous u) :
    Center.Support (radius θ) u := by
  have hi := h.base_interior hθ
  rw [section_eq hθ h.reg h.pos,
    ← Center.inside_iff hc (h.pos _ (zero_mem_disk n (radius_pos hθ.angle).le))] at hi
  refine ⟨hc,⟨0,hi⟩,hi.opposite_pos,?_,fun x hx => ?_⟩
  · intro x hx
    obtain ⟨p,hp,he⟩ := (weakBase (radius θ) u).exists_mem_inner_eq_innerSupportFun x
    change p ∈ (weakBase (radius θ) u : Set (E n)) at hp
    rw [weakBase_set (radius_pos hθ.angle) h.reg h.pos] at hp
    exact ⟨p,hp,he.trans (h.rim_limit hθ hx)⟩
  obtain ⟨p,hp,he⟩ := (body θ u).exists_mem_inner_eq_innerSupportFun (stereo x)
  obtain ⟨⟨z,t⟩,rfl⟩ := (ambient n).surjective p
  have hh := (mem_body hθ h.reg h.pos).mp hp
  refine ⟨z,(wulff_project hθ hh).1,fun y hy => ?_⟩
  have hl := hh.2 y (mem_disk.mpr (hy.le.trans (mem_disk.mp hx)))
  have hs : scale y = scale x := by rw [scale,scale,hy]
  rw [stereo_pair,h.cap_limit hθ hx,rescale] at he
  rw [stereo_pair,rescale,hs] at hl
  rw [inner_sub_right,← mul_le_mul_iff_right₀ (scale_pos x)]
  linarith only [he,hl]

theorem Approximation.on_cap (h : Approximation (radius θ) v u)
    (hθ : Nonobtuse θ) (he : Represents θ σ u) (hq : q ∈ unitCap n θ) :
    (body θ u).innerSupportFun (translate θ q) = σ q := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ.angle).surjOn hq
  rw [translate_model,h.cap_limit hθ hx,he.eq hx,rescale]

theorem Approximation.strict_on_cap (h : Approximation (radius θ) v u)
    (hθ : Nonobtuse θ) (he : Represents θ σ u) (hv : Represents θ (weight θ) v)
    (ht : t ∈ Ico (0:ℝ) 1) (hq : q ∈ unitCap n θ) :
    (body θ (blend v u t)).innerSupportFun (translate θ q) =
      (1-t) * weight θ q + t * σ q := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ.angle).surjOn hq
  rw [translate_model,(h.supported hθ ht).support_eq hx,he.eq hx,hv.eq hx,rescale,blend,
    Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

end CapillaryCM.Round
