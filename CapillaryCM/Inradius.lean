import CapillaryCM.BaseRadii

/-! # The inner and outer radii of the base -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {Ω : Set (E n)} {G : E n → E n} {M r : ℝ} {p q z : E n}


def LipOnRim (R M : ℝ) (G : E n → E n) : Prop :=
  ∀ x, ‖x‖ = R → ∀ y, ‖y‖ = R → ‖G y-G x‖ ≤ M*‖y-x‖

theorem Contact.midpoint_ball (h : Contact R Ω G) (hR : 0 < R) (hM : 0 < M)
    (hd : LipOnRim R M G) (hp : p ∈ Ω) (hq : q ∈ Ω) :
    closedBall ((1/2:ℝ) • (p+q)) (dist p q ^ 2 / (32*M*R)) ⊆ Ω := by
  intro z hz
  let c := (1/2:ℝ) • (p+q)
  have he : ‖z-c‖ ≤ dist p q ^ 2 / (32*M*R) := by
    rwa [mem_closedBall,dist_eq_norm] at hz
  apply h.complete
  intro x hx
  have ha := h.gap hR hM hd hx hp
  have hb := h.gap hR hM hd hx hq
  have ht := norm_sub_le (p-G x) (q-G x)
  rw [sub_sub_sub_cancel_right] at ht
  have hl := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hl' : dist p q ^ 2 ≤ 32*M * (⟪G x,x⟫ - ⟪c,x⟫) := by
    unfold c
    rw [real_inner_smul_left,inner_add_left,dist_eq_norm]
    linarith only [ha,hb,hl,sq_nonneg (‖p-G x‖-‖q-G x‖)]
  have hs : ⟪z-c,x⟫ ≤ dist p q ^ 2 / (32*M) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [hx]
    exact (mul_le_mul_of_nonneg_right he hR.le).trans_eq (by field_simp)
  rw [inner_sub_left] at hs
  linarith only [hs,(div_le_iff₀' (by positivity : 0 < 32*M)).mpr hl']

theorem Contact.inscribed (h : Contact R Ω G) (hR : 0 < R) (hM : 0 < M)
    (hd : LipOnRim R M G) (hc : IsCompact Ω) (hne : Ω.Nonempty) :
    ∃ z, closedBall z (outerRadius Ω ^ 2 / (32*M*R)) ⊆ Ω := by
  obtain ⟨p,hp,q,hq,he⟩ := diam_pair hc hne
  have hb := h.midpoint_ball hR hM hd hp hq
  rw [he] at hb
  obtain ⟨h₁,h₂⟩ := outerRadius_bounds hc hne
  have hn := (div_nonneg diam_nonneg (by norm_num : (0:ℝ) ≤ 2)).trans h₁
  exact ⟨_,(closedBall_subset_closedBall (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ hn h₂ 2) (by positivity))).trans hb⟩

theorem Contact.radius_bound (h : Contact R Ω G) (hn : 0 < n) (hR : 0 < R) (hM : 0 < M)
    (hd : LipOnRim R M G) (hc : IsCompact Ω) (hne : Ω.Nonempty) :
    outerRadius Ω ^ 2 / innerRadius Ω ≤ 32*M*R := by
  obtain ⟨z,hz⟩ := h.inscribed hR hM hd hc hne
  have hh := le_innerRadius hn hc (by positivity) hz
  rcases ((show 0 ≤ outerRadius Ω ^ 2 / (32*M*R) by positivity).trans hh).eq_or_lt with he|he
  · rw [← he,div_zero]
    positivity
  exact (div_le_iff₀ he).mpr ((div_le_iff₀' (by positivity)).mp hh)

theorem base_gradient (hn : 0 < n) (hu : Cap R u) (hx : x ∈ disk n R) :
    gradient u x ∈ Center.base R u := fun _ hy =>
  (le_add_of_nonneg_right (hu.height_nn hn hx)).trans (hu.le hx hy)

theorem edge_value (hu : Cap R u) (hx : ‖x‖ = R) :
    ⟪gradient u x,x⟫ = u x := by rw [inner_gradient_left,hu.robin _ hx]

theorem base_contact (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    Contact R (Center.base R u) (gradient u) := by
  refine ⟨fun _ hx => base_gradient hn hu (mem_disk.mpr hx.le),fun x hx p hp =>
    (hp x (mem_disk.mpr hx.le)).trans_eq (edge_value hu hx).symm,?_⟩
  intro p h x hx
  by_cases he : x = 0
  · have hh := hu.height_nn hn (zero_mem_disk n hR.le)
    rw [height_zero] at hh
    rwa [he,inner_zero_right]
  let t := ‖x‖ / R
  let y := t⁻¹ • x
  have h₀ : 0 < t := div_pos (norm_pos_iff.mpr he) hR
  have ht : t ≤ 1 := (div_le_one hR).mpr (mem_disk.mp hx)
  have hy : ‖y‖ = R := by
    unfold y t
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    field_simp
  have hh := hu.dilate hn (mem_disk.mpr hy.le) h₀ ht
  have he' : ⟪p,t • y⟫ ≤ u (t • y) := by
    rw [real_inner_smul_right]
    exact (mul_le_mul_of_nonneg_left ((h _ hy).trans_eq (edge_value hu hy)) h₀.le).trans hh.1
  rwa [show t • y = x from smul_inv_smul₀ h₀.ne' x] at he'

theorem grad_lipschitz (hu : Cap R u) {D : ℝ≥0}
    (hd : ∀ x ∈ disk n R, ‖D2 u x‖ ≤ D) : LipOnRim R D (gradient u) := by
  have hh : LipschitzOnWith D (fderiv ℝ u) (disk n R) :=
    (disk_convex _ _).lipschitzOnWith_of_nnNorm_fderiv_le (fun _ hx => hu.reg.diffD hx)
      (fun x hx => NNReal.coe_le_coe.mp (hd x hx))
  intro x hx y hy
  rw [← dist_eq_norm,← dist_eq_norm]
  exact ((InnerProductSpace.toDual ℝ (E n)).symm.isometry.dist_eq (fderiv ℝ u y) (fderiv ℝ u x)).le.trans
    (hh.dist_le_mul y (mem_disk.mpr hy.le) x (mem_disk.mpr hx.le))

theorem lemma_4_1_chart (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    {D : ℝ≥0} (hD : 0 < D) (hd : ∀ x ∈ disk n R, ‖D2 u x‖ ≤ D) :
    outerRadius (Center.base R u) ^ 2 / innerRadius (Center.base R u) ≤ 32*D*R :=
  (base_contact hn hR hu).radius_bound hn hR hD (grad_lipschitz hu hd)
    (Center.base_compact hR hu.reg.cont) ⟨_,base_gradient hn hu (zero_mem_disk n hR.le)⟩

end CapillaryCM
