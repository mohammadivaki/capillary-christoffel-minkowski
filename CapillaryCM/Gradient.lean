import CapillaryCM.SupportUpper
import CapillaryLp.JetBound

/-! # The gradient estimate by the maximum of s² + |∇s|² -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


def normalGradient (u : E n → ℝ) (x : E n) :=
  position u x - support u x • direction x

theorem radius_decomposition (u : E n → ℝ) (x : E n) :
    ‖position u x‖^2 = support u x ^ 2 + ‖normalGradient u x‖^2 := by
  have he : ⟪position u x,direction x⟫ = support u x := by
    rw [position,inner_direction,plane_point_self,support]
  rw [normalGradient,norm_sub_sq_real,real_inner_smul_right,he,norm_smul,
    direction_unit,mul_one,Real.norm_eq_abs,sq_abs]
  ring

theorem radius_bound (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) {C : ℝ}
    (hb : ∀ x ∈ disk n R, 0 < support u x ∧ support u x ≤ C) (hx : x ∈ disk n R) :
    ‖position u x‖ ≤ C * Real.sqrt (1 + R^2) / R := by
  have hp : Positive R u := fun y hy => by
    have hh := (hb y hy).1
    rwa [support,lt_div_iff₀ (w_pos _),zero_mul] at hh
  obtain ⟨y,hy,hm⟩ := radiusSquare_max hu hR
  apply (radius_max_le hm hx).trans
  have hc := (hb _ hy).1.trans_le (hb _ hy).2
  rcases radial_cases hu hR hn hp hy hm with ⟨_,_,he,_⟩|⟨_,_,_,he⟩
  · have hh : R ≤ Real.sqrt (1+R^2) := by
      exact (Real.le_sqrt hR.le (by positivity)).mpr (by linarith)
    rw [he,le_div_iff₀ hR]
    exact mul_le_mul (hb _ hy).2 hh hR.le hc.le
  rw [he,div_le_div_iff_of_pos_right hR]
  exact ((div_le_iff₀ (w_pos _)).mp (hb _ hy).2).trans
    (mul_le_mul_of_nonneg_left (w_le hy) hc.le)

theorem lemma_4_8_chart (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) {C : ℝ}
    (hb : ∀ x ∈ disk n R, 0 < support u x ∧ support u x ≤ C) (hx : x ∈ disk n R) :
    ‖normalGradient u x‖ ≤ C * Real.sqrt (1 + R^2) / R := by
  refine le_trans ?_ (radius_bound hn hR hu hb hx)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),radius_decomposition]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_D1 (u : E n → ℝ) (x : E n) : ‖fderiv ℝ u x‖ = ‖gradient u x‖ :=
  ((InnerProductSpace.toDual ℝ (E n)).symm.norm_map _).symm

theorem Family.jet_bound_of_positive {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} {Φ : Y → E n → ℝ}
    (h : Family R S Φ) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ D : ℝ≥0, ∀ t ∈ S, ∀ u, Cap R u → C4 R u → Positive R u →
      EqOn (sigma k u) (Φ t) (disk n R) → DiskSpace.JetBound R D u := by
  obtain ⟨C,hC,hb⟩ := h.support_bound hR hk hkn
  obtain ⟨B,hB,he⟩ := h.lemma_4_9 hR hk hkn
  let M := C * Real.sqrt (1 + R^2)
  have hM : 0 < M := by unfold M; positivity
  let D : ℝ≥0 := ⟨max M (max (M/R) B),by positivity⟩
  refine ⟨D,fun t ht u hu hs hn hq => ?_⟩
  have hp := hb t ht u hu hn hq
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun x hx =>
    (he _ ht u hu hs hq _ hx).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · rw [Real.norm_of_nonneg (hn x hx).le]
    exact ((div_le_iff₀ (w_pos _)).mp (hp _ hx).2).trans
      ((mul_le_mul_of_nonneg_left (w_le hx) hC.le).trans (le_max_left _ _))
  rw [norm_D1]
  exact (grad_radius _ _).trans ((radius_bound (hk.trans hkn) hR hu hp hx).trans
    ((le_max_left _ _).trans (le_max_right _ _)))

theorem Family.jet_bound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set Y} {Φ : Y → E n → ℝ}
    (h : Family R S Φ) (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ D : ℝ≥0, ∀ t ∈ S, ∀ u, Cap R u → C4 R u → Steiner R u →
      EqOn (sigma k u) (Φ t) (disk n R) → DiskSpace.JetBound R D u := by
  obtain ⟨D,hD⟩ := h.jet_bound_of_positive hR hk hkn
  exact ⟨D,fun t ht u hu hs hn =>
    hD t ht u hu hs (steiner_positive (hk.trans hkn) hR hu hn)⟩

end CapillaryCM
