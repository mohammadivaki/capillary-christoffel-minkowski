import CapillaryCM.Round.Discriminant

/-! # The derivative of the elementary symmetric function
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

theorem tensorMat_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (t : ℝ) :
    tensorMat (u+t • v) x = tensorMat u x + t • tensorMat v x := by
  have hh : ContDiffAt ℝ 2 (t • v) x := contDiffAt_const.smul hv
  have he : height (u+t • v) x = height u x + t * height v x := by
    simp [height,fderiv_add (cd2_diff hu) (cd2_diff hh),fderiv_const_smul (cd2_diff hv)]
    ring
  rw [tensorMat,tensorMat,tensorMat,Hess_add hu hh,Hess_smul hv,he]
  module

theorem Represents.add (he : Represents θ σ u) (hf : Represents θ Φ v) (t : ℝ) :
    Represents θ (σ+t • Φ) (u+t • v) := by
  intro x hx
  change scale x * (u x + t * v x) = σ (modelPoint θ x) + t * Φ (modelPoint θ x)
  rw [he.eq hx,hf.eq hx]
  ring

theorem radii_add (hθ : Angle θ) (hs : ContDiffOn ℝ 2 σ (unitCap n θ))
    (hf : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hq : q ∈ unitCap n θ) (t : ℝ) :
    radiiMatrix θ (σ+t • Φ) q = radiiMatrix θ σ q + t • radiiMatrix θ Φ q := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ hs
  obtain ⟨v,hv,hf'⟩ := Represents.extend (m:=2) hθ hf
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  have hd : C2 (radius θ) v := fun _ _ => hv.contDiffAt
  have hh : C2 (radius θ) (u+t • v) := fun _ h => (hc _ h).add (contDiffAt_const.smul (hd _ h))
  rw [(he.add hf' t).matrix hθ hh hx,he.matrix hθ hc hx,hf'.matrix hθ hd hx,
    tensorMat_add (hc _ hx) (hd _ hx)]
  module

theorem derivative_Qk (hθ : Angle θ) (hkn : k ≤ n) (hs : ContDiffOn ℝ 2 σ (unitCap n θ))
    (hf : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hq : q ∈ unitCap n θ) :
    HasDerivAt (fun t : ℝ => roundSigma θ k (σ+t • Φ) q)
      ((k:ℝ) * (n.choose k:ℝ) * Qk θ k σ Φ q) 0 := by
  have he : HasDerivAt (fun t : ℝ => radiiMatrix θ (σ+t • Φ) q) (radiiMatrix θ Φ q) 0 := by
    simp only [radii_add hθ hs hf hq]
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (radiiMatrix θ Φ q)).const_add
      (radiiMatrix θ σ q)
  have hg := md_hasDeriv hkn he (hasDerivAt_const (0:ℝ) (metricMatrix θ q))
  simp only [zero_smul,add_zero,map_zero,mul_zero] at hg
  rw [Qk,← mul_div_assoc,mul_assoc,mul_left_comm (k:ℝ)]
  exact (hg.const_mul _).div_const _

theorem linearized_Qk (hθ : Angle θ) (hkn : k ≤ n) (hs : ContDiffOn ℝ 2 σ (unitCap n θ))
    (hf : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hq : q ∈ unitCap n θ) :
    linearized θ k σ Φ q = (k:ℝ) * (n.choose k:ℝ) * Qk θ k σ Φ q :=
  (derivative_Qk hθ hkn hs hf hq).deriv

theorem AffineRep.Qk (he : AffineRep θ σ u) (hf : AffineRep θ Φ v) (hθ : Acute θ)
    (hu : C2 (Real.tan θ) u) (hv : C2 (Real.tan θ) v)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hs : ContDiffOn ℝ 2 σ (unitCap n θ))
    (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hx : x ∈ disk n (Real.tan θ)) :
    Round.Qk θ k σ Φ (zeta (Real.tan θ) x) =
      mixedVariation k u (model (Real.tan θ)) v x / (Hess w x).det := by
  have hh := (derivative_Qk (of_acute hθ) hkn hs hc ((zeta_bijective n hθ).mapsTo hx)).unique
    (he.derivative hf hθ hu hv hkn hx)
  have ht : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hb : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  apply mul_left_cancel₀ (mul_pos ht hb).ne'
  rw [hh,← mul_div_assoc,mul_assoc,mul_left_comm (k:ℝ)]

end CapillaryCM.Round
