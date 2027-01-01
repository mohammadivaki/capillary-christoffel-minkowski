import CapillaryCM.Round.Estimates

/-! # Location of the support maximum and bounds for the derivatives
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

variable {p d : E (n+1)} {t M δ : ℝ}

theorem remark_4_7 (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hm : MaxDirection K d) :
    (Real.cos θ < ⟪d,vertical n⟫ ∨ d ∈ ground n) ∧ ⟪d,vertical n⟫ ≠ Real.cos θ := by
  obtain ⟨u,hu,_,_,rfl,_⟩ := h.parametrization hθ hn
  rcases CapillaryCM.remark_4_7 hn hθ.tan_pos hu hm with ⟨x,hx,rfl⟩|⟨b,_,rfl⟩
  · have hh : Real.cos θ < ⟪direction x,vertical n⟫ := by
      have hv := (translated_bijective n θ).mapsTo
        ((zeta_bijective n hθ).mapsTo (mem_disk.mpr hx.le))
      rw [zeta_rhs hθ] at hv
      apply hv.2.lt_of_ne
      intro he
      apply hx.ne
      rw [← zeta_ground hθ]
      change ⟪direction x - ambient n (pole n (Real.tan θ)),vertical n⟫ = 0
      rw [pole_angle n hθ,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
        vertical_unit,one_pow,mul_one,he,sub_self]
    exact ⟨Or.inl hh,hh.ne'⟩
  · exact ⟨Or.inr (horizontal_ground b),by
      rw [show ⟪horizontal b,vertical n⟫ = 0 from vertical_component _]
      exact hθ.cos_pos.ne⟩

theorem lemma_4_9 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (Φ : E (n+1) → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Γ K ν}, SolvesOnCap θ k Φ Γ K ν →
      ∀ q ∈ unitCap n θ, roundSigma θ 1 (capSupport θ Γ ν) q ≤ C := by
  obtain ⟨φ,hd,hp,hf⟩ := chart_data (hk.trans hkn) hθ hkn Φ
  obtain ⟨C,hC,hh⟩ := (singleton_family hd hp).lemma_4_9 hθ.tan_pos hk hkn
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro Γ K ν h q hq
  obtain ⟨u,hu,he,_⟩ := h.chart (hk.trans hkn) hθ hkn (hf h)
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [he.sigma hθ hu.cap.reg hx (hk.trans hkn)]
  exact (hh 0 (mem_singleton _) u hu.cap (fun _ hz => (hu.smooth _ hz).of_le (by simp))
    hu.equation x hx).1

/-- The Cᵐ norm is computed in the fixed chart on the closed disk. -/
def DerivativesLE (θ : ℝ) (σ : E (n+1) → ℝ) (m : ℕ) (C : ℝ) :=
  ∀ j ≤ m, ∀ x ∈ disk n (Real.tan θ),
    ‖iteratedFDerivWithin ℝ j (Wide.pull θ σ) (disk n (Real.tan θ)) x‖ ≤ C

theorem AffineRep.derivatives (he : AffineRep θ σ u) (hθ : Acute θ)
    (hu : Smooth (Real.tan θ) u) {m : ℕ}
    (hh : ∀ j ≤ m, ∀ x ∈ disk n (Real.tan θ), ‖iteratedFDeriv ℝ j (support u) x‖ ≤ M) :
    DerivativesLE θ σ m M := by
  intro j hj x hx
  have hc : ContDiffAt ℝ ∞ (support u) x := (hu x hx).div w_smooth.contDiffAt (w_pos x).ne'
  rw [← iteratedFDerivWithin_congr he hx j,
    iteratedFDerivWithin_eq_iteratedFDeriv (disk_unique n hθ.tan_pos) (hc.of_le (by simp)) hx]
  exact hh j hj x hx

theorem proposition_4_10 (hθ : Acute θ) (hk : 1 ≤ k)
    (hkn : k ≤ n) (Φ : E (n+1) → ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Γ K ν}, SolvesOnCap θ k Φ Γ K ν →
      BalancedOnCap θ (capSupport θ Γ ν) → DerivativesLE θ (capSupport θ Γ ν) m C := by
  obtain ⟨φ,hd,hp,hf⟩ := chart_data (hk.trans hkn) hθ hkn Φ
  obtain ⟨C,hC,hh⟩ := CapillaryCM.proposition_4_10 hθ.tan_pos hk hkn hd hp m
  refine ⟨C,hC,?_⟩
  intro Γ K ν h hb
  obtain ⟨u,hu,he,_⟩ := h.chart (hk.trans hkn) hθ hkn (hf h)
  exact he.derivatives hθ hu.smooth (hh u ⟨hu,he.steiner hθ hu.cap.reg hb⟩)

end CapillaryCM.Round
