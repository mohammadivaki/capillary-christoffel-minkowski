import CapillaryCM.Minkowski.Dilation
import CapillaryCM.ChartBounds

/-! # Derivative bounds under dilation
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Minkowski

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open CapillaryLp.Wide CapillaryCM.Round
open scoped Matrix.Norms.Elementwise NNReal

variable {θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {φ : E n → ℝ}
    {q : E (n+1)} {z : E n}

variable {a b c d : E n} {Y Z : E n → E (n+1)} {r A B : ℝ}

variable {U V : ℕ → E n → ℝ} {M D : ℝ≥0}

open DiskSpace

theorem chart_of_jet (hu : Smooth 1 u) (h : JetBound 1 D u) :
    ChartBound 1 2 D u := by
  refine ChartBound.of_smooth zero_lt_one hu ?_
  intro j hj x hx
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    exact h.val _ hx
  · rw [norm_iteratedFDeriv_one]
    exact h.first _ hx
  rw [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one]
  exact h.second _ hx

theorem dilate_jet (hr : 0 < r) (hr' : r ≤ 1) (hu : ContDiff ℝ ∞ u)
    (h : JetBound 1 D u) : JetBound 1 D (dilate r u) := by
  have hm (x : E n) (hx : x ∈ disk n 1) : r • x ∈ disk n 1 := by
    rw [mem_disk,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr').trans (mem_disk.mp hx)
  have he (a : E n) (ha : ‖a‖ = 1) : ‖r • a‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg hr.le,ha,mul_one]
    exact hr'
  refine ⟨fun _ hx => h.val _ (hm _ hx),fun x hx =>
    ContinuousLinearMap.opNorm_le_of_unit_norm D.coe_nonneg fun a ha => ?_,fun x hx =>
    ContinuousLinearMap.opNorm_le_of_unit_norm D.coe_nonneg fun a ha =>
    ContinuousLinearMap.opNorm_le_of_unit_norm D.coe_nonneg fun b hb => ?_⟩
  · rw [dilate_deriv ((hu.differentiable (by simp)) _)]
    exact ((fderiv ℝ u _).le_of_opNorm_le (h.first _ (hm _ hx)) _).trans
      (mul_le_of_le_one_right D.coe_nonneg (he a ha))
  have hc : ContDiffAt ℝ 2 u (dilation n r x) := hu.contDiffAt.of_le (by simp)
  rw [dilate,DiskSpace.D2_linear _ hc,ContinuousLinearMap.bilinearComp_apply]
  have h₁ := ((D2 u _).le_of_opNorm_le (h.second _ (hm _ hx)) (r • a)).trans
    (mul_le_of_le_one_right D.coe_nonneg (he a ha))
  exact ((D2 u _ _).le_of_opNorm_le h₁ (r • b)).trans
    (mul_le_of_le_one_right D.coe_nonneg (he b hb))

def adjusted (r : ℝ) (u : E n → ℝ) (x : E n) := (scale (r • x))⁻¹ * u x

theorem adjusted_bound (n : ℕ) (D : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ {u : E n → ℝ}, Smooth 1 u →
      JetBound 1 D u → JetBound 1 B (adjusted r u) := by
  let g (x : E n) := (scale x)⁻¹
  have hg : ContDiff ℝ ∞ g := (scale_smooth n).inv fun _ => (scale_pos _).ne'
  obtain ⟨A,hA,hj⟩ := fixed_chart_bound (f:=g) zero_lt_one 2 (fun _ _ => hg.contDiffAt)
  have hk := hj.jet zero_lt_one (fun _ _ => hg.contDiffAt.of_le (by simp)) le_rfl
  refine ⟨((2:ℝ)^2 * (A.toNNReal:ℝ) * D).toNNReal,?_⟩
  intro r hr hr' u hu h
  have hd : ContDiff ℝ ∞ (dilate r g) := hg.comp (dilation n r).contDiff
  have hb := chart_of_jet (fun _ _ => hd.contDiffAt) (dilate_jet hr hr' hg hk)
  have hi := ChartBound.mul zero_lt_one hb (chart_of_jet hu h)
    (fun _ _ => hd.contDiffAt) hu (by positivity)
  exact hi.jet zero_lt_one (fun _ hx => (hd.contDiffAt.mul (hu _ hx)).of_le (by simp)) le_rfl

end CapillaryCM.Minkowski
