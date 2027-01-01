import CapillaryCM.Green.Identity

/-! # The mixed integral identity for the cap and the model cap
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

def normalizedSigma (θ : ℝ) (k : ℕ) (σ : E (n+1) → ℝ) (q : E (n+1)) :=
  roundSigma θ k σ q / (n.choose k:ℝ)

theorem Represents.normalized (he : Represents θ σ u) (hθ : Angle θ) (hu : C2 (radius θ) u)
    (hx : x ∈ disk n (radius θ)) (hk : k ≤ n) :
    normalizedSigma θ k σ (modelPoint θ x) = md k (tensorMat u x) 1 := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [normalizedSigma,he.sigma hθ hu hx hk,scaled_zero,mul_div_cancel_left₀ _ hc.ne']

theorem Represents.model_tensor (he : Represents θ (weight θ) v) (hθ : Angle θ)
    (hv : C2 (radius θ) v) (hx : x ∈ disk n (radius θ)) : tensorMat v x = 1 := by
  have hh := radii_weight hθ ((model_bijective n hθ).mapsTo hx)
  rw [he.matrix hθ hv hx,metricMatrix,roundIndex,translate_model,project_stereo,matrix_eq] at hh
  exact smul_right_injective (Mat n) (pow_ne_zero _ (scale_pos x).ne') hh

theorem minkowski_disk (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : ContDiff ℝ 2 u) (hr : Robin R u) (hv : C2 R v) (hb : Robin R v)
    (he : ∀ x ∈ disk n R, tensorMat v x = 1) :
    ∫ x in disk n R, scale x ^ (n+1) * (v x * md k (tensorMat u x) 1) =
      ∫ x in disk n R, scale x ^ (n+1) * (u x * md (k-1) (tensorMat u x) 1) := by
  have hc : C2 R u := fun _ _ => hu.contDiffAt
  have hh (f : E n → ℝ) (hf : C2 R f) (j : ℕ) :
      IntegrableOn (fun x => scale x ^ (n+1) * (f x * md j (tensorMat u x) 1)) (disk n R) volume :=
    (((scale_smooth n).continuous.continuousOn.pow _).mul
      (hf.cont.mul (md_cont (tensor_cont hc) continuousOn_const j))).integrableOn_compact (disk_compact n R)
  rw [← sub_eq_zero,← integral_sub (hh v hv k) (hh u hc (k-1))]
  refine Eq.trans ?_ (green_robin hR hk hkn hu hc hv hr hr hb)
  refine setIntegral_congr_fun (disk_compact n R).measurableSet fun x hx => ?_
  rw [interiorTerm,newton,he _ hx,slot_left hk hkn,slot_right hk hkn,mul_sub]

theorem minkowski_identity (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hs : CapillaryFunction θ σ) :
    capIntegral θ (fun q => weight θ q * normalizedSigma θ k σ q) =
      capIntegral θ (fun q => σ q * normalizedSigma θ (k-1) σ q) := by
  obtain ⟨u,hu,he⟩ := Represents.extend (m:=2) hθ hs.regular
  have hc : C2 (radius θ) u := fun _ _ => hu.contDiffAt
  obtain ⟨v,hv,ho,_,hb,_⟩ := standard_model (by omega : 0 < n) hθ
  have hd : C2 (radius θ) v := fun _ _ => hv.contDiffAt.of_le (by simp)
  have hh := minkowski_disk (radius_pos hθ) hk hkn hu (he.robin hθ hc hs) hd hb
    (fun _ hx => ho.model_tensor hθ hd hx)
  rw [cap_integral hθ,cap_integral hθ]
  refine Eq.trans ?_ (hh.trans ?_)
  · refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
    rw [ho.eq hx,he.normalized hθ hc hx hkn,pow_succ]
    ring
  refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
  rw [he.eq hx,he.normalized hθ hc hx (by omega),pow_succ]
  ring

end CapillaryCM.Round
