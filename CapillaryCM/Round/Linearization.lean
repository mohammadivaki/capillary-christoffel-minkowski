import CapillaryCM.Round.Operator

/-! # The linearization and the kernel in Lemma 5.4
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

def linearized (θ : ℝ) (k : ℕ) (σ Φ : E (n+1) → ℝ) (q : E (n+1)) :=
  deriv (fun t : ℝ => roundSigma θ k (σ + t • Φ) q) 0

private theorem affine_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : F) :
    HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a

theorem affine_derivative (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (hk : k ≤ n) :
    HasDerivAt (fun t : ℝ => sigma k (u + t • v) x)
      ((n.choose k : ℝ) * ((k:ℝ) * mixedVariation k u (model R) v x) / (Hess w x).det) 0 := by
  have hd := affine_deriv (Hess u x) (Hess v x)
  have he (t : ℝ) : Hess (u + t • v) x = Hess u x + t • Hess v x := by
    rw [Hess_add hu (show ContDiffAt ℝ 2 (t • v) x from
      contDiffAt_const.smul hv),Hess_smul hv]
  have hg := md_hasDeriv hk hd (hasDerivAt_const (0:ℝ) (Hess w x))
  simp only [zero_smul,add_zero,map_zero,mul_zero] at hg
  simp only [sigma,area,mixedHess,he,mixedVariation,Hess_model]
  exact (hg.const_mul _).div_const _

theorem AffineRep.derivative (hσ : AffineRep θ σ u) (hΦ : AffineRep θ Φ v)
    (hθ : Acute θ) (hu : C2 (Real.tan θ) u) (hv : C2 (Real.tan θ) v)
    (hk : k ≤ n) (hx : x ∈ disk n (Real.tan θ)) :
    HasDerivAt (fun t : ℝ => roundSigma θ k (σ + t • Φ) (zeta (Real.tan θ) x))
      ((n.choose k:ℝ) * ((k:ℝ) * mixedVariation k u (model (Real.tan θ)) v x) /
        (Hess w x).det) 0 := by
  have hh (t : ℝ) : C2 (Real.tan θ) (u + t • v) :=
    fun _ h => (hu _ h).add (contDiffAt_const.smul (hv _ h))
  simp only [fun (t : ℝ) => (hσ.add hΦ t).sigma hθ (hh t) hx hk]
  exact affine_derivative (hu _ hx) (hv _ hx) hk

theorem AffineRep.kernel_iff (hσ : AffineRep θ σ u) (hΦ : AffineRep θ Φ v)
    (hθ : Acute θ) (hu : C2 (Real.tan θ) u) (hv : C2 (Real.tan θ) v)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    EqOn (linearized θ k σ Φ) 0 (unitCap n θ) ↔
      ∀ x ∈ disk n (Real.tan θ), mixedVariation k u (model (Real.tan θ)) v x = 0 := by
  have hh (x : E n) (hx : x ∈ disk n (Real.tan θ)) :
      linearized θ k σ Φ (zeta (Real.tan θ) x) = 0 ↔
      mixedVariation k u (model (Real.tan θ)) v x = 0 := by
    have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have ht : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
    rw [linearized,(hσ.derivative hΦ hθ hu hv hkn hx).deriv,div_eq_zero_iff,
      or_iff_left (Hess_w_pos x).det_pos.ne',mul_eq_zero,or_iff_right hc.ne',
      mul_eq_zero,or_iff_right ht.ne']
  constructor
  · intro h x hx
    exact (hh x hx).mp (h ((zeta_bijective n hθ).mapsTo hx))
  intro h q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  exact (hh _ hx).mpr (h _ hx)

end CapillaryCM.Round
