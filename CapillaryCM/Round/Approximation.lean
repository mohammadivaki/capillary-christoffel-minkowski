import CapillaryCM.Surface.Construction

/-! # The approximation by (1 − t)ℓ + th in Theorem 4.4 -/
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

def blend (v u : E n → ℝ) (t : ℝ) := (1-t) • v + t • u

def Weak (R : ℝ) (u : E n → ℝ) :=
  ∀ x ∈ disk n R, ∀ b : E n, 0 ≤ formAt u x b b

structure Approximation (R : ℝ) (v u : E n → ℝ) : Prop where
  dim : 0 < n
  third : ContDiff ℝ 3 u
  pos : Positive R u
  boundary : Robin R u
  nn : Weak R u
  third₀ : ContDiff ℝ 3 v
  pos₀ : Positive R v
  boundary₀ : Robin R v
  strict₀ : Strict R v

namespace Approximation

theorem reg (h : Approximation R v u) : C2 R u :=
  fun _ _ => h.third.contDiffAt.of_le (by norm_num)

theorem reg₀ (h : Approximation R v u) : C2 R v :=
  fun _ _ => h.third₀.contDiffAt.of_le (by norm_num)

theorem third_blend (h : Approximation R v u) (t : ℝ) : ContDiff ℝ 3 (blend v u t) :=
  (contDiff_const.smul h.third₀).add (contDiff_const.smul h.third)

theorem regular (h : Approximation R v u) (t : ℝ) : C2 R (blend v u t) :=
  fun x hx => (contDiffAt_const.smul (h.reg₀ x hx)).add (contDiffAt_const.smul (h.reg x hx))

theorem positive (h : Approximation R v u) (ht : t ∈ Ico (0:ℝ) 1) :
    Positive R (blend v u t) := fun x hx =>
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (h.pos₀ x hx)) (mul_nonneg ht.1 (h.pos x hx).le)

theorem robin (h : Approximation R v u) (t : ℝ) : Robin R (blend v u t) := by
  intro x hx
  have hm := mem_disk.mpr hx.le
  have hl := (h.reg₀.diff hm).const_smul (1-t)
  have hr := (h.reg.diff hm).const_smul t
  simp [blend,fderiv_add hl hr,fderiv_const_smul (h.reg₀.diff hm),fderiv_const_smul (h.reg.diff hm),
    h.boundary₀ x hx,h.boundary x hx]

theorem form (h : Approximation R v u) (t : ℝ) (hx : x ∈ disk n R) (a b : E n) :
    formAt (blend v u t) x a b =
      (1-t) * formAt v x a b + t * formAt u x a b := by
  have hl : ContDiffAt ℝ 2 ((1-t) • v) x := contDiffAt_const.smul (h.reg₀ x hx)
  have hr : ContDiffAt ℝ 2 (t • u) x := contDiffAt_const.smul (h.reg x hx)
  rw [formAt,blend,D2_add hl hr,D2_smul (h.reg₀ x hx),D2_smul (h.reg x hx)]
  simp [formAt,altitude,height,fderiv_add (cd2_diff hl) (cd2_diff hr),
    fderiv_const_smul (h.reg₀.diff hx),fderiv_const_smul (h.reg.diff hx)]
  ring

theorem strict (h : Approximation R v u) (ht : t ∈ Ico (0:ℝ) 1) :
    Strict R (blend v u t) := by
  intro x hx b hb
  rw [h.form t hx]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht.2) (h.strict₀ x hx b hb))
    (mul_nonneg ht.1 (h.nn x hx b))

theorem hypersurface (h : Approximation (radius θ) v u) (hθ : Nonobtuse θ)
    (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)),
      Surface.FiniteSurface θ Γ (body θ (blend v u t)) ν ∧
      (∀ q ∈ Γ, ∃ C : Surface.FiniteChart Γ ν q, ContDiffAt ℝ 3 C.X C.center) ∧
      Surface.FinitePatch (radius θ) Γ ν (contact (blend v u t)) stereo ∧
      Represents θ (capSupport θ Γ ν) (blend v u t) :=
  Surface.construction h.dim hθ (h.third_blend t) (h.positive ht) (h.robin t) (h.strict ht)

theorem supported (h : Approximation (radius θ) v u) (hθ : Nonobtuse θ)
    (ht : t ∈ Ico (0:ℝ) 1) :
    Supported (radius θ) (blend v u t) (body θ (blend v u t)) := by
  obtain ⟨_,_,hΓ,_,hY,_⟩ := h.hypersurface hθ ht
  exact hY.supported hΓ (h.robin t)

theorem comparable (h : Approximation R v u) :
    ∃ c > (0:ℝ), ∀ t ∈ Ico (0:ℝ) 1, ∀ x ∈ disk n R,
      t * u x ≤ blend v u t x ∧ (t+(1-t)*c)⁻¹ * blend v u t x ≤ u x := by
  obtain ⟨C,hC⟩ := (disk_compact n R).bddAbove_image
    (h.reg₀.cont.div h.reg.cont (fun _ hx => (h.pos _ hx).ne'))
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun t ht x hx => ?_⟩
  have hv : v x ≤ max C 1 * u x :=
    (div_le_iff₀ (h.pos _ hx)).mp ((hC ⟨x,hx,rfl⟩).trans (le_max_left _ _))
  have hl := sub_pos.mpr ht.2
  have hd : 0 < t+(1-t)*max C 1 := add_pos_of_nonneg_of_pos ht.1 (by positivity)
  refine ⟨le_add_of_nonneg_left (mul_nonneg hl.le (h.pos₀ x hx).le),?_⟩
  rw [inv_mul_le_iff₀ hd]
  change (1-t) * v x + t * u x ≤ _
  linarith only [mul_le_mul_of_nonneg_left hv hl.le]

end Approximation

theorem body_scale (hθ : Nonobtuse θ)
    (hu : C2 (radius θ) u) (hp : Positive (radius θ) u)
    (hv : C2 (radius θ) v) (hq : Positive (radius θ) v)
    (ht : 0 ≤ t) (he : ∀ x ∈ disk n (radius θ), t * u x ≤ v x) :
    ∀ p ∈ body θ u, t • p ∈ body θ v := by
  intro p h
  have hh := (mem_body hθ hu hp).mp h
  apply (mem_body hθ hv hq).mpr
  refine ⟨by rw [real_inner_smul_left]; exact mul_nonneg ht hh.1,fun x hx => ?_⟩
  rw [real_inner_smul_left]
  refine (mul_le_mul_of_nonneg_left (hh.2 _ hx) ht).trans ?_
  rw [rescale,rescale,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he x hx) (scale_pos x).le

theorem Approximation.hausdorff (h : Approximation (radius θ) v u) (hθ : Nonobtuse θ) :
    Tendsto (fun t => body θ (blend v u t)) (𝓝[<] 1) (𝓝 (body θ u)) ∧
    Tendsto (fun t => weakBase (radius θ) (blend v u t)) (𝓝[<] 1) (𝓝 (weakBase (radius θ) u)) := by
  obtain ⟨c,hc,hm⟩ := h.comparable
  have hd (t) (ht : t ∈ Ico (0:ℝ) 1) : 0 ≤ (t+(1-t)*c)⁻¹ :=
    inv_nonneg.mpr (add_nonneg ht.1 (mul_nonneg (sub_nonneg.mpr ht.2.le) hc.le))
  have hr := radius_pos hθ.angle
  constructor
  · apply hausdorff_squeeze hc
    · exact fun t ht => body_scale hθ h.reg h.pos (h.regular t) (h.positive ht) ht.1
        (fun _ hx => (hm t ht _ hx).1)
    exact fun t ht => body_scale hθ (h.regular t) (h.positive ht) h.reg h.pos
      (hd _ ht) (fun _ hx => (hm t ht _ hx).2)
  apply hausdorff_squeeze hc
  · exact fun t ht => weakBase_scale hr h.reg h.pos (h.regular t) (h.positive ht) ht.1
      (fun _ hx => (hm t ht _ hx).1)
  exact fun t ht => weakBase_scale hr (h.regular t) (h.positive ht) h.reg h.pos
    (hd _ ht) (fun _ hx => (hm t ht _ hx).2)

theorem support_tendsto {m : ℕ} {ι : Type} {l : Filter ι} {U : ι → Solid m}
    {L : Solid m} {a : E m} (h : Tendsto U l (𝓝 L)) (ha : ‖a‖ ≤ 1) :
    Tendsto (fun i => (U i).innerSupportFun a) l (𝓝 (L.innerSupportFun a)) :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact (U i).abs_innerSupportFun_sub_le_dist L ha)
    (tendsto_iff_dist_tendsto_zero.mp h))

theorem Approximation.cap_limit (h : Approximation (radius θ) v u) (hθ : Nonobtuse θ)
    (hx : x ∈ disk n (radius θ)) :
    (body θ u).innerSupportFun (stereo x) = rescale u x := by
  have ht := support_tendsto (h.hausdorff hθ).1 (stereo_unit x).le
  apply tendsto_nhds_unique ht
  have hl : Tendsto (fun t => rescale (blend v u t) x) (𝓝[<] 1) (𝓝 (rescale u x)) := by
    have hc : Continuous (fun t => rescale (blend v u t) x) := by
      simp only [rescale,blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    simpa [blend] using hc.continuousWithinAt (x:=1) (s:=Iio 1) |>.tendsto
  exact hl.congr' (left_of_one.mono fun _ ht => ((h.supported hθ ht).support_eq hx).symm)

end CapillaryCM.Round
