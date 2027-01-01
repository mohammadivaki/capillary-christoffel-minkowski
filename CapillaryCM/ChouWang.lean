import CapillaryCM.Inradius

/-! # The inner and outer radius estimate of Chou and Wang

A bound on the principal radii of the boundary controls the tangential
derivative of its inverse Gauss map. We first estimate the change of
the contact point along a circular arc. The support inequalities then
place a ball in the body.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {Ω : Set (E n)} {G : E n → E n} {M r : ℝ} {p q z : E n}


variable {a b : E n} {t : ℝ}

def circleArc (R : ℝ) (x y : E n) (t : ℝ) :=
  (R / ‖x + t • (y-x)‖) • (x + t • (y-x))

theorem chord_lower (hR : 0 < R) (hx : ‖x‖ = R) (hy : ‖y‖ = R)
    (hxy : 0 ≤ ⟪x,y⟫) (_ht : t ∈ Icc (0:ℝ) 1) :
    R / 2 ≤ ‖x + t • (y-x)‖ := by
  let a := x + t • (y-x)
  have he : ⟪a,x⟫ + ⟪a,y⟫ = R^2 + ⟪x,y⟫ := by
    unfold a
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,hy,
      real_inner_comm x y]
    ring
  have hh := add_le_add (real_inner_le_norm a x) (real_inner_le_norm a y)
  rw [hx,hy,he] at hh
  change _ ≤ ‖a‖
  exact (mul_le_mul_iff_right₀ hR).mp (by linarith)

theorem tangent_projection {a b : E n} (ha : a ≠ 0) :
    ⟪a,b - (⟪a,b⟫ / ‖a‖^2) • a⟫ = 0 ∧ ‖b - (⟪a,b⟫ / ‖a‖^2) • a‖ ≤ ‖b‖ := by
  have hz := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have he : ⟪a,b - (⟪a,b⟫ / ‖a‖^2) • a⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ hz,sub_self]
  refine ⟨he,?_⟩
  let c := (⟪a,b⟫ / ‖a‖^2) • a
  have ht : ⟪c,b-c⟫ = 0 := by rw [show c = _ from rfl,real_inner_smul_left,he,mul_zero]
  have hl := norm_add_sq_real c (b-c)
  rw [ht,add_sub_cancel,mul_zero,add_zero] at hl
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change ‖b-c‖^2 ≤ ‖b‖^2
    linarith [sq_nonneg ‖c‖])

theorem circle_derivative (hR : 0 < R) (hh : R / 2 ≤ ‖x + t • (y-x)‖) :
    ‖circleArc R x y t‖ = R ∧
    ∃ b, HasDerivAt (circleArc R x y) b t ∧ ⟪circleArc R x y t,b⟫ = 0 ∧ ‖b‖ ≤ 2*‖y-x‖ := by
  let p := x + t • (y-x)
  let d := y-x
  have hp : 0 < ‖p‖ := (half_pos hR).trans_le hh
  have hf : 0 < R / ‖p‖ := div_pos hR hp
  have he : circleArc R x y t = (R / ‖p‖) • p := rfl
  have hd := line_deriv x d t
  have h := ((hasDerivAt_const t R).div (hd.norm (norm_pos_iff.mp hp)) hp.ne').smul hd
  refine ⟨by rw [he,norm_smul,Real.norm_of_nonneg hf.le,div_mul_cancel₀ _ hp.ne'],
    (R / ‖p‖) • (d - (⟪p,d⟫ / ‖p‖^2) • p),?_,?_,?_⟩
  · have hc : (R / ‖p‖) • (d - (⟪p,d⟫ / ‖p‖^2) • p) =
        (R / ‖p‖) • d + ((0 * ‖p‖ - R * (⟪p,d⟫ / ‖p‖)) / ‖p‖ ^ 2) • p := by
      rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
      congr 2
      ring
    rw [hc]
    exact h
  · rw [he,real_inner_smul_left,real_inner_smul_right,
      (tangent_projection (b:=d) (norm_pos_iff.mp hp)).1,mul_zero,mul_zero]
  rw [norm_smul,Real.norm_of_nonneg hf.le]
  exact mul_le_mul ((div_le_iff₀ hp).mpr (by change R / 2 ≤ ‖p‖ at hh; linarith))
    (tangent_projection (b:=d) (norm_pos_iff.mp hp)).2 (norm_nonneg _) (by norm_num)

def TangentBound (R M : ℝ) (G : E n → E n) : Prop :=
  ∀ x, ‖x‖ = R → DifferentiableAt ℝ G x ∧
    ∀ b : E n, ⟪x,b⟫ = 0 → ‖fderiv ℝ G x b‖ ≤ M * ‖b‖

theorem TangentBound.near (h : TangentBound R M G) (hR : 0 < R) (hM : 0 < M)
    (hx : ‖x‖ = R) (hy : ‖y‖ = R) (hxy : 0 ≤ ⟪x,y⟫) :
    ‖G y-G x‖ ≤ 2*M*‖y-x‖ := by
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ b, HasDerivAt (G ∘ circleArc R x y) b t ∧ ‖b‖ ≤ 2*M*‖y-x‖ := by
    obtain ⟨he,a,ha,ho,hb⟩ := circle_derivative hR (chord_lower hR hx hy hxy ht)
    obtain ⟨hg,hd⟩ := h _ he
    exact ⟨_,hg.hasFDerivAt.comp_hasDerivAt t ha,(hd _ ho).trans
      ((mul_le_mul_of_nonneg_left hb hM.le).trans_eq (by ring))⟩
  have hi := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=G ∘ circleArc R x y) (f':=deriv (G ∘ circleArc R x y)) (C:=2*M*‖y-x‖)
    (fun t ht => by
      obtain ⟨b,hb,_⟩ := hh t ht
      exact hb.differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun t ht => by
      obtain ⟨b,hb,hl⟩ := hh t (Ico_subset_Icc_self ht)
      rwa [hb.deriv]) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [circleArc,hx,hy,hR.ne'] using hi

theorem sideways (hn : 2 ≤ n) (hR : 0 < R) (hx : ‖x‖ = R) (y : E n) :
    ∃ z, ‖z‖ = R ∧ ⟪x,z⟫ = 0 ∧ 0 ≤ ⟪z,y⟫ := by
  have hz : x ≠ 0 := norm_pos_iff.mp (hR.trans_eq hx.symm)
  let L := (Submodule.span ℝ ({x} : Set (E n)))ᗮ
  let : Fact (Module.finrank ℝ (E n) = n-1+1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hL : Module.finrank ℝ L = n-1 :=
    Submodule.finrank_orthogonal_span_singleton (𝕜:=ℝ) hz
  let : Nontrivial L := Module.nontrivial_of_finrank_pos (by rw [hL]; omega : 0 < Module.finrank ℝ L)
  obtain ⟨z,hz⟩ := (NormedSpace.sphere_nonempty (x:=(0:L))).mpr hR.le
  have he : ‖(z : E n)‖ = R := mem_sphere_zero_iff_norm.mp hz
  have ho : ⟪x,(z : E n)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  rcases le_total 0 ⟪(z : E n),y⟫ with h|h
  · exact ⟨_,he,ho,h⟩
  exact ⟨-(z : E n),by rwa [norm_neg],by rw [inner_neg_right,ho,neg_zero],
    by rw [inner_neg_left]; exact neg_nonneg.mpr h⟩

theorem TangentBound.lipschitz (h : TangentBound R M G) (hn : 2 ≤ n)
    (hR : 0 < R) (hM : 0 < M) : LipOnRim R (4*M) G := by
  intro x hx y hy
  rcases le_total 0 ⟪x,y⟫ with hxy|hxy
  · exact (h.near hR hM hx hy hxy).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨z,hz,hxz,hzy⟩ := sideways hn hR hx y
  have hl : ‖z-x‖ ≤ ‖y-x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,norm_sub_sq_real,hx,hy,hz,
      real_inner_comm x z,real_inner_comm x y,hxz]
    linarith
  have hr : ‖y-z‖ ≤ ‖y-x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,norm_sub_sq_real,hx,hy,hz,
      real_inner_comm z y,real_inner_comm x y]
    linarith
  have h₁ := (h.near hR hM hx hz hxz.ge).trans (mul_le_mul_of_nonneg_left hl (by positivity))
  have h₂ := (h.near hR hM hz hy hzy).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (G z) _).trans (by linarith)

theorem chou_wang (hn : 2 ≤ n) (hR : 0 < R) (hM : 0 < M) (h : Contact R Ω G)
    (hd : TangentBound R M G) (hc : IsCompact Ω) (hne : Ω.Nonempty) :
    outerRadius Ω ^ 2 / innerRadius Ω ≤ 128*M*R :=
  (h.radius_bound (by omega) hR (by positivity : 0 < 4*M) (hd.lipschitz hn hR hM)
    hc hne).trans_eq (by ring)

end CapillaryCM
