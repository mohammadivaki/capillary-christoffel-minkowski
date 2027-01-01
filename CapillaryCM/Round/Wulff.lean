import CapillaryCM.Round.Positive
import CapillaryCM.WeakLimit

/-! # The bodies determined by the supporting half-spaces -/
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

theorem wulff_closed (R : ℝ) (u : E n → ℝ) : IsClosed (Wulff R u) := by
  have he : Wulff R u = {p | 0 ≤ ⟪p,vertical n⟫} ∩
      ⋂ x ∈ disk n R, {p | ⟪p,stereo x⟫ ≤ rescale u x} := by
    ext p
    simp [Wulff]
  rw [he]
  exact (isClosed_le continuous_const (continuous_id.inner continuous_const)).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const)

theorem wulff_convex (R : ℝ) (u : E n → ℝ) : Convex ℝ (Wulff R u) := by
  intro p hp q hq s t hs ht he
  constructor
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    exact add_nonneg (mul_nonneg hs hp.1) (mul_nonneg ht hq.1)
  intro x hx
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hp.2 x hx) hs)
    (mul_le_mul_of_nonneg_left (hq.2 x hx) ht)).trans_eq ?_
  rw [← add_mul,he,one_mul]

theorem wulff_project (hθ : Nonobtuse θ) (hp : ambient n (y,t) ∈ Wulff (radius θ) u) :
    y ∈ Center.base (radius θ) u ∧ t ∈ Icc 0 (rescale u 0) := by
  have ht : 0 ≤ t := hp.1.trans_eq (vertical_component (y,t))
  refine ⟨?_,ht,?_⟩
  · intro x hx
    have hh := hp.2 x hx
    rw [stereo_pair,rescale] at hh
    exact (mul_le_mul_iff_right₀ (scale_pos x)).mp
      ((le_add_of_nonneg_right (mul_nonneg ht (hθ.up hx))).trans hh)
  have hh := hp.2 _ (zero_mem_disk n (radius_pos hθ.angle).le)
  norm_num [stereo_pair,scale] at hh
  exact hh

theorem wulff_compact (hθ : Nonobtuse θ) (hu : C2 (radius θ) u) :
    IsCompact (Wulff (radius θ) u) := by
  have hc := (Center.base_compact (radius_pos hθ.angle) hu.cont).prod
    (isCompact_Icc (a:=0) (b:=rescale u 0))
  apply (hc.image (ambient n).continuous).of_isClosed_subset (wulff_closed _ _)
  intro p hp
  obtain ⟨⟨y,t⟩,rfl⟩ := (ambient n).surjective p
  exact ⟨(y,t),wulff_project hθ hp,rfl⟩

theorem wulff_zero (hp : Positive R u) : (0:E (n+1)) ∈ Wulff R u := by
  exact ⟨(inner_zero_left _).ge,fun x hx =>
    (inner_zero_left _).le.trans (mul_pos (scale_pos x) (hp x hx)).le⟩

theorem wulff_interior (hR : 0 < R) (hu : C2 R u) (hp : Positive R u) :
    (interior (Wulff R u)).Nonempty := by
  have hc : ContinuousOn (rescale u) (disk n R) :=
    (scale_smooth n).continuous.continuousOn.mul hu.cont
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMinOn ⟨0,zero_mem_disk n hR.le⟩ hc
  let r := rescale u x / 2
  have hr : 0 < r := half_pos (mul_pos (scale_pos x) (hp x hx))
  let p := r • vertical n
  have ht : 0 < ⟪p,vertical n⟫ := by
    rw [show p = _ from rfl,real_inner_smul_left,real_inner_self_eq_norm_sq,vertical_unit,
      one_pow,mul_one]
    exact hr
  refine ⟨p,mem_interior_iff_mem_nhds.mpr ?_⟩
  have hh : ∀ᶠ q in 𝓝 p, 0 < ⟪q,vertical n⟫ :=
    (continuous_id.inner continuous_const).continuousAt.eventually (lt_mem_nhds ht)
  filter_upwards [hh,ball_mem_nhds p hr] with q hq hq'
  refine ⟨hq.le,fun y hy => ?_⟩
  have hl := real_inner_le_norm q (stereo y)
  rw [stereo_unit,mul_one] at hl
  have he : ‖p‖ = r := by rw [show p = _ from rfl,norm_smul,Real.norm_of_nonneg hr.le,vertical_unit,mul_one]
  refine (hl.trans ?_).trans (hm hy)
  have hv := norm_le_norm_sub_add q p
  rw [mem_ball,dist_eq_norm] at hq'
  unfold r at hq' he
  linarith

def body (θ : ℝ) (u : E n → ℝ) : Solid (n+1) := by
  classical
  exact if h : Nonobtuse θ ∧ C2 (radius θ) u ∧ Positive (radius θ) u then
    ⟨Wulff (radius θ) u,wulff_convex _ _,wulff_compact h.1 h.2.1,⟨0,wulff_zero h.2.2⟩⟩
  else 0

theorem body_eq (hθ : Nonobtuse θ) (hu : C2 (radius θ) u) (hp : Positive (radius θ) u) :
    (body θ u : Set (E (n+1))) = Wulff (radius θ) u := by
  rw [body,dite_eq_left ⟨hθ,hu,hp⟩]
  rfl

theorem mem_body (hθ : Nonobtuse θ) (hu : C2 (radius θ) u) (hp : Positive (radius θ) u) :
    p ∈ body θ u ↔ p ∈ Wulff (radius θ) u := by
  change p ∈ (body θ u : Set (E (n+1))) ↔ _
  rw [body_eq hθ hu hp]

theorem body_has_interior (hθ : Nonobtuse θ) (hu : C2 (radius θ) u)
    (hp : Positive (radius θ) u) :
    (interior (body θ u : Set (E (n+1)))).Nonempty := by
  rw [body_eq hθ hu hp]
  exact wulff_interior (radius_pos hθ.angle) hu hp

theorem body_supported (hθ : Nonobtuse θ) (hu : C2 (radius θ) u) (hp : Positive (radius θ) u)
    (hr : Robin (radius θ) u)
    (hm : ∀ x ∈ disk n (radius θ), contact u x ∈ Wulff (radius θ) u) :
    Supported (radius θ) u (body θ u) := by
  refine ⟨fun _ h => ((mem_body hθ hu hp).mp h).1,hr,fun x hx =>
    ⟨(mem_body hθ hu hp).mpr (hm x hx),fun p hp' => ?_⟩⟩
  rw [contact_value]
  exact ((mem_body hθ hu hp).mp hp').2 _ hx

theorem strict_supported (hθ : Nonobtuse θ) (hu : C2 (radius θ) u) (hp : Positive (radius θ) u)
    (hr : Robin (radius θ) u) (hs : Strict (radius θ) u) :
    Supported (radius θ) u (body θ u) :=
  body_supported hθ hu hp hr (fun _ hx =>
    wulff_strict (radius_pos hθ.angle) hθ.radius_le hu hp hr hs hx)

end CapillaryCM.Round
