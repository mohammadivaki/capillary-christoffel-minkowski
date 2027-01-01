import CapillaryCM.Rank.Frame

/-! # The boundary equation in a null direction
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

/-- Here rescale f is φ^(−1/k). The inequality on height f is precisely
the conormal inequality in Theorem 3.1. -/
structure RankData (R : ℝ) (k : ℕ) (f u : E n → ℝ) : Prop where
  pos : 0 < R
  upper : R ≤ 1
  low : 1 ≤ k
  high : k < n
  regular : C3 R u
  data : C2 R f
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ formAt f x b b
  boundary : ∀ x, ‖x‖ = R → 0 ≤ height f x
  robin : Robin R u
  semidef : ∀ x ∈ disk n R, (tensorMat u x).PosSemidef
  level : ∀ x ∈ disk n R, 0 < scaledSigma k 0 (tensorMat u x)
  equation : ∀ x ∈ disk n R, recipSigma k 0 (tensorMat u x) = rescale f x

/-- The right hand side f = φ^(1/k) of the root equation, expressed in
terms of its reciprocal rescale f in the chart. -/
def rootDatum (f : E n → ℝ) (x : E n) := (rescale f x)⁻¹

namespace RankData

theorem rhs_pos (h : RankData R k f u) (hx : x ∈ disk n R) : 0 < rescale f x := by
  rw [← h.equation _ hx]
  exact Real.rpow_pos_of_pos (h.level _ hx) _

theorem root_equation (h : RankData R k f u) (hx : x ∈ disk n R) :
    Froot k (tensorMat u x) = rootDatum f x := by
  rw [Froot,h.equation _ hx,rootDatum]

theorem differentiated (h : RankData R k f u) (hx : x ∈ disk n R) (a : E n) :
    dotF k (tensorMat u x) (fderiv ℝ (tensorMat u) x a) = fderiv ℝ (rootDatum f) x a := by
  have hd := Froot_diff (h.level _ hx)
  have hc := tensorMat_diff (h.regular _ hx)
  have hh : EqOn (Froot k ∘ tensorMat u) (rootDatum f) (disk n R) :=
    fun z hz => h.root_equation hz
  have he := disk_deriv_eq h.pos hx (hd.comp x hc)
    ((cd2_diff (rescale_regular (h.data _ hx))).inv (h.rhs_pos hx).ne') hh
  change fderiv ℝ (Froot k ∘ tensorMat u) x = fderiv ℝ (rootDatum f) x at he
  rw [← he,fderiv_comp _ hd hc]
  rfl

theorem principal_conormal (h : RankData R k f u) (hx : ‖x‖ = R) :
    act (tensorMat u x) x = normalEntry R x (tensorMat u x) • x := by
  have hm := mem_disk.mpr hx.le
  apply ext_inner_right ℝ
  intro a
  obtain ⟨b,t,hb,rfl⟩ := split_radial h.pos hx a
  have hh : ⟪act (tensorMat u x) x,b⟫ = 0 := by
    rw [inner_act,form_symm (h.semidef _ hm).isHermitian,
      mixed_entry_zero h.pos h.regular.c2 h.robin hx hb]
  rw [inner_add_right,inner_add_right,hh,real_inner_smul_left,hb,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_left,inner_act,real_inner_self_eq_norm_sq,hx,
    normalEntry,div_mul_cancel₀ _ (pow_ne_zero 2 h.pos.ne'),mul_zero]

/-- The first equality in (3.2). Differentiate in the conormal direction
and isolate the conormal term in the principal frame. -/
theorem eq_3_2_split (h : RankData R k f u) (hx : ‖x‖ = R)
    {B : TangentFrame x} (hb : B.Principal (tensorMat u x)) (a : E n) :
    normalEntry R x (fderiv ℝ (tensorMat u) x a) =
      fderiv ℝ (rootDatum f) x a / normalF R k x (tensorMat u x) -
        ∑ i, B.tangentF k (tensorMat u x) i / normalF R k x (tensorMat u x) *
          form (fderiv ℝ (tensorMat u) x a) (B i) (B i) := by
  have hm := mem_disk.mpr hx.le
  have hp := normalF_pos h.pos hx h.low h.high (h.semidef _ hm) (h.level _ hm)
  have hc := B.contraction h.pos hx h.low h.high.le (h.semidef _ hm).isHermitian
    (h.level _ hm) (h.principal_conormal hx) hb (tensorMat_D_symm (h.regular _ hm) a)
  rw [h.differentiated hm a] at hc
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div,← sub_div,eq_div_iff hp.ne',hc,add_sub_cancel_right,mul_comm]

/-- The second equality in (3.2). Substitute (3.1) in each tangential
summand. The vectors B i have unit length in the orthonormal chart frame. -/
theorem eq_3_2_sum (hθ : Angle θ) (h : RankData (radius θ) k f u) (hx : ‖x‖ = radius θ)
    {B : TangentFrame x} (hb : B.Principal (tensorMat u x)) :
    normalEntry (radius θ) x (fderiv ℝ (tensorMat u) x (stereoOblique θ x)) =
      fderiv ℝ (rootDatum f) x (stereoOblique θ x) / normalF (radius θ) k x (tensorMat u x) +
        ∑ i, B.tangentF k (tensorMat u x) i / normalF (radius θ) k x (tensorMat u x) *
          (form (tensorMat u x) (B i) (B i) - normalEntry (radius θ) x (tensorMat u x)) *
          Real.cot θ := by
  rw [h.eq_3_2_split hx hb,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [eq_3_1 hθ h.regular h.robin hx (B.perp i) (B.perp i),real_inner_self_eq_norm_sq,
    B.unit,one_pow,normalEntry]
  ring

/-- Use one-homogeneity of F in the second equality in (3.2). -/
theorem eq_3_2 (hθ : Angle θ) (h : RankData (radius θ) k f u) (hx : ‖x‖ = radius θ) :
    normalEntry (radius θ) x (fderiv ℝ (tensorMat u) x (stereoOblique θ x)) =
      (fderiv ℝ (rootDatum f) x (stereoOblique θ x) + Real.cot θ *
        (rootDatum f x - normalEntry (radius θ) x (tensorMat u x) * dotF k (tensorMat u x) 1)) /
        normalF (radius θ) k x (tensorMat u x) := by
  have hm := mem_disk.mpr hx.le
  obtain ⟨B,hb⟩ := TangentFrame.exists_principal (h.semidef _ hm).isHermitian
    (h.principal_conormal hx)
  have he := B.euler h.pos hx h.low h.high.le (h.semidef _ hm).isHermitian (h.level _ hm)
    (h.principal_conormal hx) hb
  rw [h.root_equation hm] at he
  rw [eq_3_2_sum hθ h hx hb,← Finset.sum_mul]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div,he]
  ring

/-- Write (3.2) for the radial coordinate vector x = sin θ μ. -/
theorem normal_derivative (h : RankData R k f u) (hx : ‖x‖ = R) :
    normalEntry R x (fderiv ℝ (tensorMat u) x x) =
      (fderiv ℝ (rootDatum f) x x + (scale x - 1) *
        (rootDatum f x - normalEntry R x (tensorMat u x) * dotF k (tensorMat u x) 1)) /
        normalF R k x (tensorMat u x) := by
  obtain ⟨θ,hθ,rfl⟩ := angle_of_radius h.pos
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hn := eq_3_2 hθ h hx
  have he (c : ℝ) (H : Mat n) :
      normalEntry (radius θ) x (c • H) = c * normalEntry (radius θ) x H := by
    rw [normalEntry,form_smul,normalEntry,mul_div_assoc]
  rw [stereoOblique,map_smul,he,map_smul,smul_eq_mul,Real.cot_eq_cos_div_sin] at hn
  rw [scale_rim hθ hx,add_sub_cancel_left]
  apply mul_left_cancel₀ (inv_ne_zero hs.ne')
  rw [hn]
  ring

theorem boundary_root (h : RankData R k f u) (hx : ‖x‖ = R) :
    0 ≤ fderiv ℝ (rootDatum f) x x + (scale x - 1) * rootDatum f x := by
  have hm := mem_disk.mpr hx.le
  have hpos := h.rhs_pos hm
  have hd := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x
    (cd2_diff (rescale_regular (h.data _ hm))).hasFDerivAt
  rw [show fderiv ℝ (rootDatum f) x = _ from hd.fderiv]
  change 0 ≤ -(rescale f x ^ 2)⁻¹ * fderiv ℝ (rescale f) x x + (scale x - 1) * (rescale f x)⁻¹
  have he : -fderiv ℝ (rescale f) x x + (scale x - 1) * rescale f x = scale x * height f x := by
    rw [rescale_D (h.data.diff hm),real_inner_self_eq_norm_sq,rescale,height]
    linear_combination scale x * f x * scale_mul x
  apply le_trans (div_nonneg (mul_nonneg (scale_pos x).le (h.boundary _ hx))
    (sq_nonneg (rescale f x)))
  rw [← he]
  exact le_of_eq (by field_simp)

theorem radial_nonneg (h : RankData R k f u) (hx : ‖x‖ = R) (hz : form (tensorMat u x) x x = 0) :
    0 ≤ form (fderiv ℝ (tensorMat u) x x) x x := by
  have hm := mem_disk.mpr hx.le
  have hn := normalF_pos h.pos hx h.low h.high (h.semidef _ hm) (h.level _ hm)
  have he : normalEntry R x (tensorMat u x) = 0 := by rw [normalEntry,hz,zero_div]
  have hh : 0 ≤ normalEntry R x (fderiv ℝ (tensorMat u) x x) := by
    rw [h.normal_derivative hx,he,zero_mul,sub_zero]
    exact div_nonneg (h.boundary_root hx) hn.le
  rw [normalEntry,le_div_iff₀ (sq_pos_of_pos h.pos),zero_mul] at hh
  exact hh

theorem tangent_nonneg (h : RankData R k f u) (hx : ‖x‖ = R)
    (ha : ⟪x,a⟫ = 0) (hz : form (tensorMat u x) a a = 0) :
    0 ≤ form (fderiv ℝ (tensorMat u) x x) a a := by
  have hc : 0 ≤ scale x - 1 := by
    rw [sub_nonneg,scale,le_div_iff₀ (by positivity),hx]
    nlinarith [h.upper,h.pos]
  rw [tangential_identity h.pos h.regular h.robin hx ha,hz,sub_zero]
  exact mul_nonneg hc (mul_nonneg (by positivity)
    (form_nn (h.semidef x (mem_disk.mpr hx.le)) _))

theorem step_one (h : RankData R k f u) (hx : ‖x‖ = R)
    (hs : ¬ (tensorMat u x).PosDef) :
    ∃ a : E n, a ≠ 0 ∧ form (tensorMat u x) a a = 0 ∧
      0 ≤ form (fderiv ℝ (tensorMat u) x x) a a := by
  by_cases hz : form (tensorMat u x) x x = 0
  · exact ⟨x,norm_pos_iff.mp (h.pos.trans_eq hx.symm),hz,h.radial_nonneg hx hz⟩
  have hh := h.semidef x (mem_disk.mpr hx.le)
  obtain ⟨a,ha,he⟩ : ∃ a : E n, a ≠ 0 ∧ form (tensorMat u x) a a ≤ 0 := by
    by_contra! hpos
    exact hs (Matrix.PosDef.of_dotProduct_mulVec_pos hh.isHermitian fun a ha => by
      simpa only [form,star_trivial,WithLp.ofLp_toLp] using
        hpos (WithLp.toLp 2 a) (by simpa))
  have hs' := le_antisymm he (form_nn hh a)
  have hm := null_act hh hs'
  have ht : ⟪x,a⟫ = 0 := by
    have hc := act_adjoint hh.isHermitian x a
    rw [h.principal_conormal hx,real_inner_smul_left,hm,inner_zero_right] at hc
    exact (mul_eq_zero.mp hc).resolve_left (div_ne_zero hz (pow_ne_zero _ h.pos.ne'))
  obtain ⟨B,hB⟩ := TangentFrame.exists_principal hh.isHermitian (h.principal_conormal hx)
  obtain ⟨i,hi⟩ : ∃ i, act (tensorMat u x) (B i) = 0 := by
    by_contra! hne
    apply ha
    apply orthogonal_to_frame B ht
    intro i
    obtain ⟨l,hl⟩ := hB i
    have hp : l ≠ 0 := by rintro rfl; rw [zero_smul] at hl; exact hne _ hl
    have he := act_adjoint hh.isHermitian a (B i)
    rw [hm,inner_zero_left,hl,real_inner_smul_right] at he
    rw [rimVector,real_inner_smul_right,(mul_eq_zero.mp he.symm).resolve_left hp,mul_zero]
  have hi' : form (tensorMat u x) (B i) (B i) = 0 := by rw [← inner_act,hi,inner_zero_left]
  exact ⟨_,Submodule.coe_eq_zero.not.mpr (B.orthonormal.ne_zero i),hi',
    h.tangent_nonneg hx (B.perp i) hi'⟩

end RankData

end CapillaryCM.Round
