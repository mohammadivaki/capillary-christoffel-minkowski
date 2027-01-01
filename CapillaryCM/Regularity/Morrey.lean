import CapillaryCM.Regularity.CalderonZygmund

/-! # A uniform Hölder estimate for the first derivatives
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Regularity

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open TauCeti Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise
variable {B r s t : ℝ} {a b z : E n} {α β : ℝ≥0} {p : ℝ≥0∞}
    {L : DualMat n} {A : Mat n} {F : E n → DualMat n}

def exponent (n : ℕ) : ℝ≥0 := 1 - n / ((n:ℝ≥0)+1)

theorem exponent_pos (n : ℕ) : 0 < exponent n := by
  rw [exponent,tsub_pos_iff_lt,div_lt_one (by positivity)]
  exact lt_add_one _

theorem exponent_lt (hn : 0 < n) : exponent n < 1 :=
  tsub_lt_self zero_lt_one (by positivity)

theorem midpoint_subset (hx : x ∈ closedBall z (r/4)) (hy : y ∈ closedBall z (r/4)) :
    ball (midpoint ℝ x y) ‖x-y‖ ⊆ ball z r := by
  intro t ht
  rw [mem_ball,← dist_eq_norm] at ht
  have hm := dist_midpoint_left (𝕜:=ℝ) x y
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hm
  rw [mem_ball]
  linarith [mem_closedBall.mp hx,mem_closedBall.mp hy,dist_triangle_right x y z,
    dist_triangle t (midpoint ℝ x y) z,dist_triangle (midpoint ℝ x y) x z]

theorem morrey (n : ℕ) (D : ℝ≥0) :
    ∃ B, ∀ {z : E n} {r : ℝ} {u : E n → ℝ}, ContDiff ℝ 2 u →
      eLpNorm (D2 u) (↑((n:ℝ≥0)+1) : ℝ≥0∞) (volume.restrict (ball z r)) ≤ D →
      HolderOnWith B (exponent n) (fderiv ℝ u) (closedBall z (r/4)) := by
  let p : ℝ≥0 := n+1
  let V := (volume : Measure (E n)).real (ball 0 1)
  let C := (2:ℝ) ^ (n + 1) / ((n:ℝ) * V) *
    ((n:ℝ) * V * ((p:ℝ) - 1) / ((p:ℝ) - n)) ^ (1 - 1 / (p:ℝ)) *
      2 ^ (1 - n / (p:ℝ)) * D
  have hp : (n:ℝ≥0) < p := lt_add_one _
  have hp' : (Module.finrank ℝ (E n) : ℝ≥0) < p := by rwa [finrank_euclideanSpace_fin]
  have ha : (exponent n : ℝ) = 1 - n / (p:ℝ) := by
    change ((1 - n / p : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_sub ((div_le_one (by unfold p; positivity)).mpr hp.le),
      NNReal.coe_one,NNReal.coe_div,NNReal.coe_natCast]
  refine ⟨C.toNNReal,fun {z r u} hu hd => HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  have hr := midpoint_subset hx hy
  have hD := (eLpNorm_mono_measure (D2 u) (Measure.restrict_mono hr le_rfl)).trans hd
  have hm := dist_le_of_contDiffOn_ball_midpoint_of_finrank_lt
    (μ:=volume) (x:=x) (y:=y) (hu.fderiv_right (m:=1) (by norm_num)).contDiffOn hp' hD
  rw [finrank_euclideanSpace_fin] at hm
  rw [ha]
  exact hm.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))

theorem first_estimate (hn : 0 < n) (hL : Elliptic L) :
    ∃ ε > (0:ℝ), ∀ (z : E n) (R B : ℝ), 0 < R →
      ∃ D : ℝ≥0, ∀ (u : E n → ℝ) (F : E n → DualMat n), ContDiff ℝ 2 u →
        ContinuousOn F (ball z R) →
        (∀ x ∈ ball z R, dist (principal n (F x)) (principal n L) ≤ ε) →
        (∀ x ∈ ball z R, |u x| ≤ B) → (∀ x ∈ ball z R, |F x (Hess u x)| ≤ B) →
        HolderOnWith D (exponent n) (fderiv ℝ u) (closedBall z (R/2/4)) := by
  have hp : (1:ℝ≥0∞) < ↑((n:ℝ≥0)+1) :=
    ENNReal.one_lt_coe_iff.mpr (lt_add_of_pos_left _ (by positivity))
  obtain ⟨ε,hε,he⟩ := cz_estimate hL hp ENNReal.coe_ne_top
  refine ⟨ε,hε,?_⟩
  intro z R B hR
  obtain ⟨D,hD⟩ := he z _ R B (half_lt_self hR)
  obtain ⟨K,hK⟩ := morrey n D
  exact ⟨K,fun u F hu hf hm h₁ h₂ => hK hu (hD u F hu hf hm h₁ h₂)⟩

end CapillaryCM.Regularity
