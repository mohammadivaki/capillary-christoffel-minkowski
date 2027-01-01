import CapillaryCM.Round.MixedIntegral
import CapillaryCM.Normalization

/-! # Uniqueness modulo horizontal linear functions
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

theorem order_of_mixed_bound (hk : 1 ≤ k) (hb : 0 < B)
    (hi : A ^ ((k:ℝ)/(k+1)) * B ^ (1/(k+1:ℝ)) ≤ B) : A ≤ B := by
  by_contra! h
  have ht : 0 < (k:ℝ)/(k+1) := by positivity
  have hh := (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hb.le h ht)
    (Real.rpow_pos_of_pos hb (1/(k+1:ℝ)))).trans_le hi
  rw [← Real.rpow_add hb,← add_div,div_self (by positivity : (k:ℝ) + 1 ≠ 0),
    Real.rpow_one] at hh
  exact lt_irrefl _ hh

theorem equality_by_log_concavity (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hf : CapillaryFunction θ Φ)
    (hp : ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < tensor θ σ q b b)
    (hq : ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < tensor θ Φ q b b)
    (he : EqOn (roundSigma θ k σ) (roundSigma θ k Φ) (unitCap n θ)) :
    ∃ a : ℝ, 0 < a ∧ ∃ p ∈ ground n, ∀ q ∈ unitCap n θ, Φ q = a * σ q + ⟪p,q⟫ := by
  obtain ⟨ha,h,h'⟩ := minkowski_inequality hθ hk hkn hs hf hp hq
  obtain ⟨hb,g,_⟩ := minkowski_inequality hθ hk hkn hf hs hq hp
  have hh (f : E (n+1) → ℝ) : mixedIntegral θ k σ f = mixedIntegral θ k Φ f :=
    setIntegral_congr_fun (unitCap_compact n (of_acute hθ)).measurableSet
      (fun q hq => congrArg (f q * ·) (he hq))
  rw [hh Φ] at h
  rw [← hh σ] at g
  have hm := le_antisymm (order_of_mixed_bound hk hb h) (order_of_mixed_bound hk ha g)
  apply h'.mp
  rw [hh Φ,hm,← Real.rpow_add hb,← add_div,div_self (by positivity : (k:ℝ) + 1 ≠ 0),
    Real.rpow_one]

theorem unique_support (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (hf : CapillaryFunction θ Φ)
    (hp : ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < tensor θ σ q b b)
    (hq : ∀ q ∈ unitCap n θ, ∀ b ≠ (0 : E n), 0 < tensor θ Φ q b b)
    (he : EqOn (roundSigma θ k σ) (roundSigma θ k Φ) (unitCap n θ)) :
    ∃ p ∈ ground n, ∀ q ∈ unitCap n θ, Φ q = σ q + ⟪p,q⟫ := by
  obtain ⟨a,ha,p,hp',hscale⟩ := equality_by_log_concavity hθ hk hkn hs hf hp hq he
  obtain ⟨u,hu,hu'⟩ := AffineRep.extend hθ hs.regular
  obtain ⟨v,hv,hv'⟩ := AffineRep.extend hθ hf.regular
  obtain ⟨L,hL⟩ := (hu'.homothetic hv' hθ a).mpr ⟨p,hp',hscale⟩
  have hσ : EqOn (sigma k u) (sigma k v) (disk n (Real.tan θ)) := by
    intro x hx
    rw [← hu'.sigma hθ hu hx hkn,← hv'.sigma hθ hv hx hkn]
    exact he ((zeta_bijective n hθ).mapsTo hx)
  have heq : EqOn (mixedHess k u (model (Real.tan θ))) (mixedHess k v (model (Real.tan θ)))
      (disk n (Real.tan θ)) := by
    intro x hx
    rw [mixedHess,mixedHess,Hess_model]
    exact ((area_eq_iff (φ:=sigma k v) hkn).mpr (hσ hx)).trans ((area_eq_iff hkn).mpr rfl).symm
  have ha' := equal_scales hθ.tan_pos hk hkn (hu'.cap hθ hu hs hp)
    (hv'.cap hθ hv hf hq) (model_cap n _) heq ha hL
  exact ⟨p,hp',fun q hq => by simpa only [ha',one_mul] using hscale q hq⟩

end CapillaryCM.Round
