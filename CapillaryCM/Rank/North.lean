import CapillaryCM.Rank.Local

/-! # Interior points in a common projective chart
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

variable {O : E (n+1) ≃ₗᵢ[ℝ] E (n+1)} {S : ℝ}

def rimHeight (R : ℝ) := 2 / (1 + R^2) - 1

theorem rimHeight_eq (hx : ‖x‖ = R) : scale x - 1 = rimHeight R := by
  rw [scale,hx,rimHeight]

theorem height_lt_iff (hR : 0 < R) (x : E n) :
    rimHeight R < scale x - 1 ↔ ‖x‖ < R := by
  rw [rimHeight,scale,sub_lt_sub_iff_right,
    div_lt_div_iff₀ (by positivity) (by positivity),← sq_lt_sq₀ (norm_nonneg _) hR.le]
  constructor <;> intro h <;> linarith

theorem height_le_iff (hR : 0 < R) (x : E n) :
    rimHeight R ≤ scale x - 1 ↔ x ∈ disk n R := by
  rw [rimHeight,scale,sub_le_sub_iff_right,
    div_le_div_iff₀ (by positivity) (by positivity),mem_disk,← sq_le_sq₀ (norm_nonneg _) hR.le]
  constructor <;> intro h <;> linarith

theorem rimHeight_nn (hR : 0 < R) (hr : R ≤ 1) : 0 ≤ rimHeight R := by
  rw [rimHeight,sub_nonneg,le_div_iff₀ (by positivity)]
  nlinarith

theorem transition_height (hy : y ∈ chartRegion O) :
    scale (transition O y) - 1 = ⟪O (direction y),vertical n⟫ := by
  rw [← stereo_height,transition_eq hy]

def north (n : ℕ) := LinearIsometryEquiv.refl ℝ (E (n+1))

theorem north_region (y : E n) : y ∈ chartRegion (north n) := by
  change -1 < ⟪direction y,vertical n⟫
  rw [direction_vertical]
  exact (by norm_num : (-1:ℝ) < 0).trans (inv_pos.mpr (w_pos y))

theorem north_height (y : E n) : scale (transition (north n) y) - 1 = (w y)⁻¹ :=
  (transition_height (north_region y)).trans (direction_vertical y)

theorem north_covers (hx : ‖x‖ < 1) : ∃ y, transition (north n) y = x := by
  have hp : 0 < scale x - 1 := by
    have hh := (height_lt_iff one_pos _).mpr hx
    norm_num [rimHeight] at hh
    exact sub_pos.mpr hh
  let y := (scale x / (scale x - 1)) • x
  have he : (scale x - 1) • ambient n (y,1) = stereo x := by
    rw [← map_smul,stereo]
    simp only [Prod.smul_mk,smul_eq_mul,mul_one,y,smul_smul,mul_div_cancel₀ _ hp.ne']
  rw [← direction_smul,smul_smul] at he
  have hh := congrArg norm he
  rw [norm_smul,direction_unit,stereo_unit,mul_one,
    Real.norm_of_nonneg (mul_pos hp (w_pos y)).le] at hh
  rw [hh,one_smul] at he
  refine ⟨y,?_⟩
  change project (direction y) = x
  rw [he,project_stereo]

theorem north_subcap (hR : 0 < R) (hx : ‖transition (north n) x‖ < R) :
    ∃ S, ‖x‖ < S ∧ Subcap (north n) S R := by
  have hi := (height_lt_iff hR _).mpr hx
  rw [north_height,w_formula] at hi
  have hs : ContinuousAt (fun s : ℝ => (Real.sqrt (1 + s^2))⁻¹) ‖x‖ :=
    (continuousAt_const.add (continuousAt_id.pow 2)).sqrt.inv₀ (show Real.sqrt (1 + ‖x‖^2) ≠ 0 by positivity)
  obtain ⟨S,hS,hS'⟩ : ∃ S : ℝ, ‖x‖ < S ∧ rimHeight R < (Real.sqrt (1 + S^2))⁻¹ :=
    ((eventually_mem_nhdsWithin (a:=‖x‖) (s:=Ioi ‖x‖)).and (hs.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds hi))).exists
  have he (y : E n) (hy : y ∈ disk n S) : ‖transition (north n) y‖ < R := by
    rw [← height_lt_iff hR,north_height]
    exact hS'.trans_le (inv_anti₀ (w_pos _) (w_le hy))
  exact ⟨S,hS,(norm_nonneg x).trans_lt hS,fun z _ => north_region z,
    fun z hz => mem_disk.mpr (he _ hz).le,fun z hz => he _ (mem_disk.mpr hz.le)⟩

theorem common_subcap (hR : 0 < R) (hr : R ≤ 1) (hx : ‖x‖ < R) (hy : ‖y‖ < R) :
    ∃ (S : ℝ) (a b : E n), Subcap (north n) S R ∧ ‖a‖ < S ∧ ‖b‖ < S ∧
      transition (north n) a = x ∧ transition (north n) b = y := by
  obtain ⟨a,rfl⟩ := north_covers (hx.trans_le hr)
  obtain ⟨b,rfl⟩ := north_covers (hy.trans_le hr)
  rcases le_total ‖a‖ ‖b‖ with h|h
  · obtain ⟨S,hS,hs⟩ := north_subcap hR hy
    exact ⟨S,a,b,hs,h.trans_lt hS,hS,rfl,rfl⟩
  obtain ⟨S,hS,hs⟩ := north_subcap hR hx
  exact ⟨S,a,b,hs,hS,h.trans_lt hS,rfl,rfl⟩

end CapillaryCM.Round
