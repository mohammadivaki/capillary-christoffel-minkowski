import CapillaryCM.Inradius
import CapillaryLp.ReflectedLimit

/-! # Lemma 4.2 and the ordinary support function -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal
variable {K : Solid (n+1)} {p d : E (n+1)} {M c t a b : ℝ} {D : ℝ≥0}
    {U : ℕ → E n → ℝ} {A : ℕ → Solid (n+1)}

theorem base_body_iff {p : E n} : p ∈ Center.base R u ↔ (p,0) ∈ body R u := by
  constructor
  · intro h
    exact ⟨le_rfl,fun x hx => by simpa [plane] using h x hx⟩
  exact fun h x hx => by simpa [plane] using h.2 x hx

theorem tilt_bound (hR : 0 < R) (_hx : x ∈ disk n R)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < b → ‖x‖ = R)
    (hd : ‖a • direction x - b • vertical n‖ = 1) :
    a ≤ Real.sqrt (1 + R^2) / R := by
  rw [le_div_iff₀ hR]
  rcases hb.eq_or_lt with hz|hz
  · rw [← hz,zero_smul,sub_zero,norm_smul,direction_unit,Real.norm_of_nonneg ha,mul_one] at hd
    rw [hd,one_mul]
    exact (Real.le_sqrt hR.le (by positivity)).mpr (by linarith)
  have he := congrArg (· ^ 2) hd
  rw [norm_sub_sq_real,norm_smul,norm_smul,direction_unit,vertical_unit,
    Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,real_inner_smul_left,
    real_inner_smul_right,direction_vertical] at he
  have hw := w_pos x
  have hh : w x ^ 2 = 1 + R^2 := by rw [w_sq,hr hz]
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  field_simp at he
  have hl := sq_nonneg (a - b * w x)
  linarith only [congrArg (fun y => y * w x) he,hl,hh,congrArg (fun y => a^2*y) hh]

theorem standard_down (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hb : 0 ≤ b) :
    (solid R u).innerSupportFun (b • (-vertical n)) = 0 := by
  have hp := base_gradient hn hu (zero_mem_disk n hR.le)
  have hz := (mem_solid hn hR hu).mpr (base_body_iff.mp hp)
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr fun p hp => ?_) ?_
  · rw [real_inner_smul_right,inner_neg_right]
    exact mul_nonpos_of_nonneg_of_nonpos hb (neg_nonpos.mpr (solid_upper hn hR hu hp))
  have h := ConvexBody.inner_le_innerSupportFun (b • (-vertical n)) hz
  simpa only [real_inner_smul_right,inner_neg_right,vertical_component,neg_zero,mul_zero] using h

theorem lemma_4_2_chart (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hm : ∀ x ∈ disk n R, |support u x| ≤ M) (hd : ‖d‖ = 1) :
    |(solid R u).innerSupportFun d| ≤ M * Real.sqrt (1 + R^2) / R := by
  have hM := (abs_nonneg _).trans (hm _ (zero_mem_disk n hR.le))
  rcases normal_cases hR d with ⟨b,hb,rfl⟩|⟨x,hx,a,b,ha,hb,hr,rfl⟩
  · rw [standard_down hn hR hu hb,abs_zero]
    positivity
  rw [standard_tilt hn hR hu hx ha.le hb hr,abs_mul,abs_of_pos ha,
    mul_comm a, mul_div_assoc]
  exact mul_le_mul (hm _ hx) (tilt_bound hR hx ha.le hb hr hd) ha.le hM

theorem solid_radius (hn : 0 < n) (hR : 0 < R) (hu : Cap R u)
    (hm : ∀ x ∈ disk n R, |support u x| ≤ M) (hp : p ∈ solid R u) :
    ‖p‖ ≤ M * Real.sqrt (1 + R^2) / R := by
  by_cases he : p = 0
  · have hM := (abs_nonneg _).trans (hm _ (zero_mem_disk n hR.le))
    rw [he,norm_zero]
    positivity
  have hd := NormedSpace.norm_normalize he
  have hh := ConvexBody.inner_le_innerSupportFun (NormedSpace.normalize p) hp
  have h : ⟪p,NormedSpace.normalize p⟫ = ‖p‖ := by
    calc
      _ = ⟪‖p‖ • NormedSpace.normalize p,NormedSpace.normalize p⟫ := by
        rw [NormedSpace.norm_smul_normalize]
      _ = _ := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hd,one_pow,mul_one]
  exact h.symm.le.trans (hh.trans ((le_abs_self _).trans (lemma_4_2_chart hn hR hu hm hd)))

theorem solid_selection (hn : 0 < n) (hR : 0 < R) (hM : 0 ≤ M) (hu : ∀ i, Cap R (U i))
    (hm : ∀ i, ∀ x ∈ disk n R, |support (U i) x| ≤ M) :
    ∃ (K : Solid (n+1)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun i => solid R (U (φ i))) atTop (𝓝 K) :=
  ConvexBody.blaschke_selection (K:=fun i => solid R (U i))
    (R:=M * Real.sqrt (1 + R^2) / R) (by positivity)
    (fun i _ hp => solid_radius hn hR (hu i) (hm i) hp)

end CapillaryCM
