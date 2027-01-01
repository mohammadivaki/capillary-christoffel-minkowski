import CapillaryCM.SupportMaximum
import CapillaryCM.Normalization

/-! # The two regions of integration in Lemma 4.6

For either region we use a small ball only to estimate its spherical area.
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {a : E n} {t : ℝ}

/-- In the affine chart this is the part of the spherical cap where
the component of the unit normal along the horizontal axis a is at least t. -/
def sphericalPatch (R : ℝ) (a : E n) (t : ℝ) :=
  disk n R ∩ {y | t ≤ ⟪horizontal a, direction y⟫}

theorem patch_compact (R : ℝ) (a : E n) (t : ℝ) : IsCompact (sphericalPatch R a t) :=
  (disk_compact n R).inter_right
    (isClosed_le continuous_const (continuous_const.inner (direction_cont n)))

theorem patch_subset : sphericalPatch R a t ⊆ disk n R := inter_subset_left

theorem horizontal_component (a y : E n) :
    ⟪horizontal a,direction y⟫ = ⟪a,y⟫ / w y := by
  rw [horizontal,inner_direction,plane,add_zero]

/-- With R = tan θ the first threshold is sin θ / 2. -/
def threshold (R : ℝ) := R / 2 / Real.sqrt (1 + R^2)

theorem threshold_pos (hR : 0 < R) : 0 < threshold R := by
  unfold threshold
  positivity

theorem half_patch (hR : 0 < R) (x : E n) :
    ∃ z, closedBall z (R/4) ⊆ disk n R ∧
      ∀ y ∈ closedBall z (R/4), ‖x‖ * (R/2) ≤ ⟪x,y⟫ := by
  let z := (3*R/(4*‖x‖)) • x
  have hz : ‖z‖ ≤ 3*R/4 := by
    by_cases h : x = 0
    · simp [z,h]
      positivity
    rw [show z = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by field_simp)
  have he : ⟪x,z⟫ = ‖x‖ * (3*R/4) := by
    by_cases h : x = 0
    · simp [h]
    unfold z
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨z,fun y hy => ?_,fun y hy => ?_⟩
  · rw [mem_closedBall,dist_eq_norm] at hy
    have hh := norm_add_le (y-z) z
    rw [sub_add_cancel] at hh
    exact mem_disk.mpr (by linarith)
  rw [mem_closedBall,dist_eq_norm] at hy
  have hh := (abs_le.mp (xy_estimate x (y-z))).1
  rw [inner_sub_right,he] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hy (norm_nonneg x)]

/-- The same positive lower bound for the areas works for every horizontal
axis and for the thresholds sin θ / 2 and zero. -/
theorem patch_area (n : ℕ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : E n, ‖a‖ = 1 → ∀ t ≤ threshold R,
      c ≤ ∫ y in sphericalPatch R a t, sphericalDensity y := by
  have hc := sphericalDensity_cont n R
  obtain ⟨d,hd,_,hp⟩ := cont_lower hR hc (fun x _ => sphericalDensity_pos x)
  refine ⟨ballVol n (R/4) * d,mul_pos (ballVol_pos _ (by positivity)) hd,?_⟩
  intro a ha t ht
  obtain ⟨z,hz,he⟩ := half_patch hR a
  have hz' : closedBall z (R/4) ⊆ sphericalPatch R a t := by
    intro y hy
    refine ⟨hz hy,ht.trans ?_⟩
    rw [horizontal_component]
    have h := he y hy
    rw [ha,one_mul] at h
    exact (div_le_div_of_nonneg_left (by positivity) (w_pos y) (w_le (hz hy))).trans
      (div_le_div_of_nonneg_right h (w_pos y).le)
  have hi := (hc.mono (patch_subset (a:=a) (t:=t))).integrableOn_compact
    (μ:=volume) (patch_compact _ _ _)
  have hn : ∀ᵐ y ∂volume.restrict (sphericalPatch R a t), 0 ≤ sphericalDensity y :=
    (ae_restrict_iff' (patch_compact R a t).measurableSet).mpr
      (Eventually.of_forall fun y _ => (sphericalDensity_pos y).le)
  refine le_trans ?_ (setIntegral_mono_set hi hn (Eventually.of_forall fun _ h => hz' h))
  have hd' : ContinuousOn (fun _ : E n => d) (closedBall z (R/4)) := continuousOn_const
  have hl := setIntegral_mono_on (μ:=volume) (hd'.integrableOn_compact (isCompact_closedBall _ _))
    (hi.mono_set hz') measurableSet_closedBall (fun y hy => hp y (hz hy))
  rwa [setIntegral_const,smul_eq_mul,ballVol_center] at hl

/-- First restrict the integral to the spherical region, then use the
supporting plane there. -/
theorem patch_integral (hu : Cap R u) (hp : Positive R u) {B : ℝ}
    (hl : ∀ y ∈ sphericalPatch R a t, B ≤ support u y) :
    B * (∫ y in sphericalPatch R a t, sphericalDensity y) ≤ supportMoment R u 1 := by
  have hc := sphericalDensity_cont n R
  have hd := hc.mul (support_cont hu.reg)
  have hm := patch_compact R a t
  have hs : sphericalPatch R a t ⊆ disk n R := patch_subset
  have hb : ContinuousOn (fun y : E n => B * sphericalDensity y) (sphericalPatch R a t) :=
    continuousOn_const.mul (hc.mono hs)
  simp only [supportMoment,Real.rpow_one]
  refine le_trans ?_ (integral_mono_disk hd
    (fun y hy => (mul_pos (sphericalDensity_pos y) (support_pos hp y hy)).le) hs)
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hb.integrableOn_compact hm)
    ((hd.mono hs).integrableOn_compact hm) hm.measurableSet
  intro y hy
  rw [mul_comm B]
  exact mul_le_mul_of_nonneg_left (hl y hy) (sphericalDensity_pos y).le

end CapillaryCM
