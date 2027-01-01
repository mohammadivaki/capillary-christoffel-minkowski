import CapillaryCM.Center.Hessian

/-! # Entropy densities in the homotopy and in the Steiner normalization
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Center

open CapillaryLp

variable {n : ℕ} {R δ ε : ℝ} {h f a J : E n → ℝ} {x y z b : E n} {j : ℝ → ℝ}


def EntropyDerivative (j : ℝ → ℝ) : Prop :=
  ∃ (ψ : ℝ → ℝ) (c : ℝ), Admissible ψ ∧ 0 < c ∧
    ∀ t > 0, deriv ψ t = c * j t

theorem square_derivative : EntropyDerivative id := by
  refine ⟨fun r => r ^ 2,2,Or.inl rfl,by norm_num,fun t _ => ?_⟩
  simp

def pathEntropy (k : ℕ) (r : ℝ) :=
  if k = 1 then -Real.log r else r ^ (1 - (k:ℝ))

theorem pathEntropy_eq {k : ℕ} (hk : 1 < k) {r : ℝ} (hr : 0 < r) :
    pathEntropy k r = 1 / r ^ (k-1) := by
  rw [pathEntropy,ite_eq_right hk.ne',show 1-(k:ℝ) = -((k-1:ℕ):ℝ) by
    rw [Nat.cast_sub hk.le,Nat.cast_one]; ring,
    Real.rpow_neg hr.le,Real.rpow_natCast,one_div]

theorem power_derivative {k : ℕ} (hk : 1 ≤ k) :
    Admissible (pathEntropy k) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ t > 0, deriv (pathEntropy k) t = c * negInvPow k t := by
  rcases hk.eq_or_lt with rfl|hl
  · rw [show pathEntropy 1 = fun r => -Real.log r by ext; simp [pathEntropy]]
    refine ⟨Or.inr (Or.inr rfl),1,one_pos,fun t _ => ?_⟩
    simp [negInvPow]
  have hp : (1:ℝ) < k := by exact_mod_cast hl
  let p : ℝ := 1-k
  have hn : p < 0 := sub_neg.mpr hp
  rw [show pathEntropy k = (fun r : ℝ => r ^ p) by ext; simp [pathEntropy,hl.ne',p]]
  refine ⟨Or.inr (Or.inl ⟨p,hn,rfl⟩),-p,neg_pos.mpr hn,fun t ht => ?_⟩
  rw [(Real.hasDerivAt_rpow_const (p:=p) (.inl ht.ne')).deriv,
    show p-1 = -(k:ℝ) by unfold p; ring,Real.rpow_neg ht.le,Real.rpow_natCast,negInvPow,neg_mul_neg]

theorem centered_scale (ha : Weight a) {ψ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (he : ∀ t > 0, deriv ψ t = c * j t) :
    Centered R a J (deriv ψ) h y ↔ Centered R a J j h y := by
  refine and_congr_right (fun hy => forall_congr' fun b => ?_)
  have hm : moment R a J (deriv ψ) h y b = c * moment R a J j h y b := by
    rw [moment,moment,← integral_const_mul]
    refine setIntegral_congr_fun (disk_compact _ _).measurableSet fun x hx => ?_
    simp only [density,he _ (hy.pos ha hx),mul_assoc]
  rw [hm,mul_eq_zero,or_iff_right hc.ne']

theorem path_centered (ha : Weight a) {k : ℕ} (hk : 1 ≤ k) :
    Centered R a J (deriv (pathEntropy k)) h y ↔ Centered R a J (negInvPow k) h y := by
  obtain ⟨c,hc,he⟩ := (power_derivative hk).2
  exact centered_scale ha hc he

theorem EntropyDerivative.unique (hR : 0 < R) (ha : Weight a) (hJ : Weight J)
    (hj : EntropyDerivative j) (hh : Support R h) :
    ∃! y, Centered R a J j h y := by
  obtain ⟨ψ,c,hψ,hc,he⟩ := hj
  simp_rw [← centered_scale ha hc he]
  exact unique_admissible hR ha hJ hψ hh

end CapillaryCM.Center
