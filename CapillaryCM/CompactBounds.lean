import CapillaryCM.ChartBounds

/-! # The compactness estimate from Proposition 4.10
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


open scoped NNReal Matrix.Norms.Elementwise

variable {α : ℝ≥0} {C : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {S : Set Y} {Φ : Y → E n → ℝ}

theorem ChartBound.second_holder (hu : ChartBound R 3 C u) (hR : 0 < R)
    (hs : Smooth R u) (ha : α ≤ 1) :
    HolderOnWith (C.toNNReal + 2*C.toNNReal) α (D2 u) (disk n R) := by
  have hc : C3 R u := fun _ hx => (hs _ hx).of_le (by simp)
  have he := hu.jet hR hc.c2 (by decide)
  refine LipschitzOnWith.holderOnWith_of_norm_le ?_ he.second ha
  apply (disk_convex n R).lipschitzOnWith_of_nnNorm_fderiv_le
    (fun x hx => (cd3_D2 (hc x hx)).differentiableAt one_ne_zero)
  intro x hx
  have hh := hu 3 le_rfl _ hx
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (disk_unique n hR)
    ((hs _ hx).of_le (by simp)) hx,← norm_iteratedFDeriv_fderiv (n:=2),
    ← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one] at hh
  exact NNReal.coe_le_coe.mp (hh.trans (Real.le_coe_toNNReal _))

theorem SmoothFamily.affine_bounds (h : SmoothFamily R S Φ) (hR : 0 < R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ S, ∀ u, Normalized R k (Φ t) u → ChartBound R m C u := by
  obtain ⟨C,hC,he⟩ := h.proposition_4_10 hR hk hkn m
  have hw : Smooth R (w (n:=n)) := fun _ _ => w_smooth.contDiffAt
  obtain ⟨B,hB,hb⟩ := fixed_chart_bound hR m hw
  refine ⟨(2:ℝ)^m * C * B,by positivity,?_⟩
  intro t ht u hu
  have hs : Smooth R (support u) := fun x hx =>
    (hu.smooth x hx).div w_smooth.contDiffAt (w_pos _).ne'
  have hc := ChartBound.of_smooth hR hs (he t ht u hu)
  exact (hc.mul hR hb hs hw hC.le).congr fun x _ => div_mul_cancel₀ _ (w_pos x).ne'

end CapillaryCM
