import CapillaryCM.SphericalPatch

/-! # The upper support estimate in Lemma 4.6

The mixed integral identity and Newton–Maclaurin bound the first moment.
We integrate over the region where the horizontal component is at
least sin θ / 2 if the maximum is horizontal, and over the half cap
if it is attained in the interior.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal Matrix.Norms.Elementwise
open CapillaryLp.DiskSpace (SmoothNear)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} {Φ : Y → E n → ℝ} {a : Y} {φ : E n → ℝ}

variable {d : E (n+1)} {a : E n}

/-- The supporting plane at (max ŝ) d. -/
theorem MaxDirection.plane_le (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hm : MaxDirection (solid R u) d) (hy : y ∈ disk n R) :
    (solid R u).innerSupportFun d * ⟪d,direction y⟫ ≤ support u y := by
  rw [← real_inner_smul_left,← Double.patch_support (solid_patch hn hR hu) hy]
  exact ConvexBody.inner_le_innerSupportFun _ hm.contact

theorem horizontal_maximum (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hp : Positive R u) (hm : MaxDirection (solid R u) (horizontal a)) :
    (solid R u).innerSupportFun (horizontal a) * threshold R *
      (∫ y in sphericalPatch R a (threshold R), sphericalDensity y) ≤ supportMoment R u 1 := by
  apply patch_integral hu hp
  intro y hy
  exact (mul_le_mul_of_nonneg_left hy.2 (hm.pos hn hR hu).le).trans (hm.plane_le hn hR hu hy.1)

theorem polar_axis (hn : 0 < n) (x : E n) : ∃ a : E n, ‖a‖ = 1 ∧ x = ‖x‖ • a := by
  by_cases hx : x = 0
  · exact ⟨e ⟨0,hn⟩,norm_e _,by simp [hx]⟩
  exact ⟨_,NormedSpace.norm_normalize hx,by
    rw [NormedSpace.normalize,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]⟩

/-- On the half cap the horizontal contribution is nonnegative, and the
vertical contribution is at least cos θ cos θ₀. -/
theorem half_cap_cosine (hx : ‖x‖ < R) (ha : x = ‖x‖ • a) (hy : y ∈ sphericalPatch R a 0) :
    (Real.sqrt (1 + R^2))⁻¹ ^ 2 ≤ ⟪direction x,direction y⟫ := by
  have hh : 0 ≤ ⟪a,y⟫ / w y := (horizontal_component a y) ▸ hy.2
  have hxy : 0 ≤ ⟪x,y⟫ := by
    conv_rhs => lhs; rw [ha]
    rw [real_inner_smul_left]
    exact mul_nonneg (norm_nonneg _) ((le_div_iff₀ (w_pos y)).mp hh |>.trans' (by simp))
  have hs : 0 < (Real.sqrt (1 + R^2))⁻¹ := by positivity
  calc
    _ ≤ (w x)⁻¹ * (w y)⁻¹ := by
      rw [sq]
      exact mul_le_mul (inv_anti₀ (w_pos x) (w_le (mem_disk.mpr hx.le)))
        (inv_anti₀ (w_pos y) (w_le hy.1)) hs.le (inv_pos.mpr (w_pos _)).le
    _ ≤ _ := by
      rw [show direction x = ambient n (normal x) from rfl,inner_direction,plane,normal,
        real_inner_smul_left,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg (inv_pos.mpr (w_pos x)).le hxy)) (inv_pos.mpr (w_pos y)).le

theorem interior_maximum (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hp : Positive R u) (hm : MaxDirection (solid R u) (direction x))
    (hx : ‖x‖ < R) (ha : x = ‖x‖ • a) :
    (solid R u).innerSupportFun (direction x) * ((Real.sqrt (1 + R^2))⁻¹ ^ 2) *
      (∫ y in sphericalPatch R a 0, sphericalDensity y) ≤ supportMoment R u 1 := by
  apply patch_integral hu hp
  intro y hy
  exact (mul_le_mul_of_nonneg_left (half_cap_cosine hx ha hy)
    (hm.pos hn hR hu).le).trans (hm.plane_le hn hR hu hy.1)

theorem position_from_integral (hn : 0 < n) (hR : 0 < R) :
    ∃ c > 0, ∀ {u : E n → ℝ}, Cap R u → Positive R u →
      ∀ x ∈ disk n R, ‖position u x‖ ≤ supportMoment R u 1 / c := by
  obtain ⟨c,hc,he⟩ := patch_area n hR
  have ht := threshold_pos hR
  have hc' : 0 < min (threshold R) ((Real.sqrt (1 + R^2))⁻¹ ^ 2) * c :=
    mul_pos (lt_min ht (by positivity)) hc
  refine ⟨_,hc',?_⟩
  intro u hu hp y hy
  obtain ⟨d,hm⟩ := max_direction_exists (solid R u)
  have hM := hm.pos hn hR hu
  refine (hm.radius ((solid_patch hn hR hu).mem _ hy)).trans ((le_div_iff₀ hc').mpr ?_)
  rw [← mul_assoc]
  rcases remark_4_7 hn hR hu hm with ⟨x,hx,rfl⟩|⟨a,ha,rfl⟩
  · obtain ⟨a,ha,hax⟩ := polar_axis hn x
    refine le_trans ?_ (interior_maximum hn hR hu hp hm hx hax)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le)
      (he a ha 0 ht.le) hc.le (by positivity)
  · refine le_trans ?_ (horizontal_maximum hn hR hu hp hm)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left _ _) hM.le)
      (he a ha _ le_rfl) hc.le (mul_pos hM ht).le

theorem first_integral (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    {l H : ℝ} (hl : 0 < l) (hu : Solves R k 1 φ u) (hf : Between R l H φ) :
    supportMoment R u 1 ≤ (H / n.choose k * sphericalMass n R) /
        (l / (n.choose k:ℝ)) ^ Wide.fraction k := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have he := hu.moment_comparison hR hk hkn hl hf
  rw [Wide.alpha,sub_self,mul_zero,add_zero,supportMoment_zero] at he
  rwa [le_div_iff₀ (by positivity),mul_comm]

theorem Family.support_bound (h : Family R S Φ) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ S, ∀ u, Cap R u → Positive R u →
      EqOn (sigma k u) (Φ t) (disk n R) →
      ∀ x ∈ disk n R, 0 < support u x ∧ support u x ≤ C := by
  obtain ⟨l,H,hl,_,hf⟩ := h.uniform
  obtain ⟨c,hc,he⟩ := position_from_integral (hk.trans hkn) hR
  refine ⟨max 1 ((H / n.choose k * sphericalMass n R) /
    (l / (n.choose k:ℝ)) ^ Wide.fraction k / c),
    zero_lt_one.trans_le (le_max_left _ _),fun t ht u hu hp hq x hx => ?_⟩
  have hv : Solves R k 1 (Φ t) u := ⟨hu,hp,fun _ hy => by
    rw [hq hy,sub_self,Real.rpow_zero,one_mul]⟩
  exact ⟨support_pos hp x hx,(support_radius u x).trans ((he hu hp x hx).trans
    ((div_le_div_of_nonneg_right (first_integral hR hk hkn hl hv (hf t ht)) hc.le).trans
      (le_max_right _ _)))⟩

/-- The C² version in the affine chart. -/
theorem Family.lemma_4_6 (h : Family R S Φ) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ S, ∀ u, Cap R u → Steiner R u →
      EqOn (sigma k u) (Φ t) (disk n R) →
      ∀ x ∈ disk n R, 0 < support u x ∧ support u x ≤ C := by
  obtain ⟨C,hC,hh⟩ := h.support_bound hR hk hkn
  exact ⟨C,hC,fun t ht u hu hs => hh t ht u hu (steiner_positive (hk.trans hkn) hR hu hs)⟩

end CapillaryCM
