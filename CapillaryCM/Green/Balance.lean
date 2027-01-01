import CapillaryCM.Green.Identity

/-! # The necessary moment conditions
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
open scoped Matrix.Norms.Elementwise

variable {H P D G : Mat n}

def horizontalLinear (a : E n) (q : E (n+1)) := ⟪q,horizontal a⟫

theorem horizontal_rep (θ : ℝ) (a : E n) :
    Represents θ (horizontalLinear a) (innerSL ℝ a) := by
  intro x _
  rw [Function.comp_apply,horizontalLinear,horizontal_inner]
  rfl

theorem horizontal_capillary (hθ : Angle θ) (a : E n) :
    CapillaryFunction θ (horizontalLinear a) := by
  refine ⟨(contDiff_id.inner ℝ contDiff_const).contDiffOn,?_⟩
  rintro q ⟨hq,hg⟩
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  have hh := (model_rim hθ).mp hg
  exact ((horizontal_rep θ a).boundary_iff hθ (linear_c2 _ _) hh).mpr (linear_robin _ _ _ hh)

theorem linear_tensor (L : E n →L[ℝ] ℝ) (x : E n) : tensorMat L x = 0 := by
  rw [tensorMat,linear_hess,height,L.hasFDerivAt.fderiv,sub_self,zero_smul,smul_zero,add_zero]

theorem horizontal_tensor (hθ : Angle θ) (a : E n) (hq : q ∈ unitCap n θ) (b c : E n) :
    tensor θ (horizontalLinear a) q b c = 0 := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  have h := linear_c2 (radius θ) (innerSL ℝ a)
  rw [(horizontal_rep θ a).tensor_eq hθ h hx,← form_Hess (h x hx),linear_hess,
    height,(innerSL ℝ a).hasFDerivAt.fderiv]
  simp [form]

theorem balance_disk (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : ContDiff ℝ 2 u) (hr : Robin R u) (L : E n →L[ℝ] ℝ) :
    ∫ x in disk n R, scale x ^ (n+1) * (L x * md k (tensorMat u x) 1) = 0 := by
  refine Eq.trans ?_ (green_robin hR hk hkn hu (fun _ _ => hu.contDiffAt) (linear_c2 R L)
    hr hr (linear_robin R L))
  exact setIntegral_congr_fun (disk_compact n R).measurableSet fun x _ => by
    rw [interiorTerm,newton,linear_tensor,map_zero,mul_zero,sub_zero,slot_left hk hkn]

theorem balance_moment (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (a : E n) :
    capIntegral θ (fun q => ⟪q,horizontal a⟫ * roundSigma θ k σ q) = 0 := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ hs.regular
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  have hh := balance_disk (radius_pos hθ) hk hkn hu (he.robin hθ hc hs) (innerSL ℝ a)
  rw [cap_integral hθ]
  refine Eq.trans ?_ ((congrArg ((n.choose k:ℝ) * ·) hh).trans (mul_zero _))
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
  rw [horizontal_inner,he.sigma hθ hc hx hkn,scaled_zero,pow_succ,innerSL_apply_apply]
  ring

theorem necessary (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ)) :
    BalancedOnCap θ Φ := by
  intro i
  refine Eq.trans ?_ (balance_moment hθ hk hkn hs (e i))
  refine setIntegral_congr_fun (unitCap_compact n hθ).measurableSet fun q hq => ?_
  rw [he hq]

end CapillaryCM.Round
