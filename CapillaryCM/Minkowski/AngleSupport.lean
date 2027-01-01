import CapillaryCM.Minkowski.Mixed

/-! # Strict convexity under a small change of angle
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Minkowski

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open Matrix CapillaryLp.TraceEstimate CapillaryCM.Round CapillaryCM.Surface

theorem shape_one (u : E n → ℝ) (x : E n) : shape 1 u x = tensorMat u x := by
  simp [shape,coefficient,tensorMat]

set_option maxHeartbeats 800000 in
theorem shape_cont (hu : ContDiff ℝ 2 u) :
    Continuous (fun z : ℝ × E n => shape (max z.1 (1/2)) u z.2) := by
  have hh : Continuous (Hess u) := by
    refine continuous_iff_continuousAt.mpr fun x =>
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    exact ((cd2_D2_cont (hu.contDiffAt (x:=x))).clm_apply (continuousAt_const (y:=e i))).clm_apply
      (continuousAt_const (y:=e j))
  have hg : Continuous (height u) := continuous_iff_continuousAt.mpr fun x =>
    (height_diff (hu.contDiffAt (x:=x))).continuousAt
  have hm : Continuous (fun z : ℝ × E n => max z.1 (1/2)) :=
    continuous_fst.max continuous_const
  have hs : Continuous (fun z : ℝ × E n => scale (max z.1 (1/2) • z.2)) :=
    ((scale_smooth n).continuous.comp (hm.smul continuous_snd))
  have hc : Continuous (fun z : ℝ × E n => coefficient (max z.1 (1/2)) z.2) :=
    (hs.inv₀ (fun _ => (scale_pos _).ne')).div (hm.pow 2)
      (fun z => pow_ne_zero _ (lt_max_of_lt_right (by norm_num : (0:ℝ) < 1/2)).ne')
  exact (hc.smul (hh.comp continuous_snd)).add
    ((hg.comp continuous_snd).smul (continuous_const (y:=(1:Mat n))))

theorem form_shape_cont (hu : ContDiff ℝ 2 u) :
    Continuous (fun z : ℝ × E n × E n =>
      form (shape (max z.1 (1/2)) u z.2.1) z.2.2 z.2.2) := by
  have he : Continuous (fun z : Mat n × E n => form z.1 z.2 z.2) := by
    simp_rw [← inner_act]
    exact (((action n).continuous.comp continuous_fst).clm_apply continuous_snd).inner continuous_snd
  have hi : Continuous (fun z : ℝ × E n × E n => (z.1,z.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hj : Continuous (fun z : ℝ × E n × E n => z.2.2) := continuous_snd.snd
  have hk := ((shape_cont hu).comp hi).prodMk hj
  have hl := he.comp hk
  exact hl

theorem shape_lower (h : StrictSupport R u) (hu : ContDiff ℝ 2 u) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in 𝓝 1, ∀ x ∈ disk n R, ∀ a : E n, ‖a‖ = 1 →
      c ≤ form (shape t u x) a a := by
  obtain ⟨c,hc,hl⟩ := h.lower
  refine ⟨c/2, half_pos hc, ?_⟩
  have hm := form_shape_cont hu
  have hv : ∀ᶠ t : ℝ in 𝓝 1, ∀ y ∈ disk n R ×ˢ sphere (0:E n) 1,
      c/2 < form (shape (max t (1/2)) u y.1) y.2 y.2 := by
    apply ((disk_compact n R).prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually
    rintro ⟨x,b⟩ ⟨hx,hb⟩
    refine (hm.continuousAt (x:=(1,x,b))).eventually (lt_mem_nhds ?_)
    dsimp only
    rw [max_eq_left (by norm_num : (1:ℝ)/2 ≤ 1),shape_one]
    have hh := hl x hx b
    rw [mem_sphere_zero_iff_norm.mp hb,one_pow,mul_one] at hh
    linarith
  filter_upwards [hv, le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)] with t ht ht'
  rw [max_eq_left ht'] at ht
  exact fun x hx a ha => (ht (x,a) ⟨hx,mem_sphere_zero_iff_norm.mpr ha⟩).le

theorem shape_positive (h : StrictSupport R u) (hu : ContDiff ℝ 2 u) :
    ∀ᶠ t : ℝ in 𝓝 1, ∀ x ∈ disk n R, (shape t u x).PosDef := by
  obtain ⟨c,hc,hc'⟩ := shape_lower h hu
  filter_upwards [hc'] with t ht
  intro x hx
  have hs : (shape t u x).IsHermitian :=
    ((isHermitian_hessianMatrix (h.reg _ hx)).smul (star_trivial (coefficient t x))).add
      (isHermitian_one.smul (star_trivial (height u x)))
  have hp (b : E n) (hb : b ≠ 0) : 0 < form (shape t u x) b b :=
    (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hb))).trans_le
      (unit_lower (ht _ hx) b)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hs
  intro b hb
  simpa only [form,star_trivial,WithLp.ofLp_toLp] using hp (WithLp.toLp 2 b) (by simpa)

theorem undilate_shape (ht : 0 < t) (hu : ContDiffAt ℝ 2 u x) :
    tensorMat (dilate t⁻¹ u) (t • x) = shape t u x := by
  have hh := dilate_reg (r:=t⁻¹) (x:=t • x) (u:=u) (by rwa [inv_smul_smul₀ ht.ne'] : ContDiffAt ℝ 2 u _)
  rw [← shape_dilate ht hh]
  have he : dilate t (dilate t⁻¹ u) = u := by
    ext y
    change u (t⁻¹ • t • y) = _
    rw [inv_smul_smul₀ ht.ne']
  rw [he]

theorem angle_support (ht : 0 < t) (h : StrictSupport R u)
    (hp : ∀ x ∈ disk n R, (shape t u x).PosDef) :
    StrictSupport (t*R) (dilate t⁻¹ u) := by
  have he (x : E n) : ‖t⁻¹ • x‖ = ‖x‖/t := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  have hm (x : E n) (hx : x ∈ disk n (t*R)) : t⁻¹ • x ∈ disk n R := by
    rw [mem_disk,he,div_le_iff₀' ht]
    exact mem_disk.mp hx
  refine ⟨fun _ hx => dilate_reg (h.reg _ (hm _ hx)),?_,?_⟩
  · intro x hx
    have hy : ‖t⁻¹ • x‖ = R := by rw [he,hx,mul_div_cancel_left₀ _ ht.ne']
    rw [dilate_deriv (h.reg.diff (mem_disk.mpr hy.le)),h.robin _ hy]
    rfl
  intro x hx
  have hh := undilate_shape ht (h.reg _ (hm x hx))
  rw [smul_inv_smul₀ ht.ne'] at hh
  exact hh.symm ▸ hp _ (hm _ hx)

end CapillaryCM.Minkowski
