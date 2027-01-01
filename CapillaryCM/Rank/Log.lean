import CapillaryCM.Rank.SupportMinimum
import CapillaryCM.CapData

/-! # The logarithmic boundary condition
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

theorem log_pull (hθ : Angle θ) (hk : 1 ≤ k)
    (hp : ∀ q ∈ unitCap n θ, 0 < Φ q) (he : Represents θ (invRoot k Φ) f) :
    EqOn (fun x => -(k:ℝ) * Real.log (rescale f x))
      ((Real.log ∘ Φ) ∘ modelPoint θ) (disk n (radius θ)) := by
  intro x hx
  have hpos := hp _ ((model_bijective n hθ).mapsTo hx)
  have hc : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  dsimp only
  rw [he hx]
  simp only [Function.comp_apply,invRoot,Real.log_rpow hpos]
  field_simp

theorem log_rim (hθ : Nonobtuse θ) (hk : 1 ≤ k)
    (hp : ∀ q ∈ unitCap n θ, 0 < Φ q) (he : Represents θ (invRoot k Φ) f)
    (hf : C2 (radius θ) f) (hx : ‖x‖ = radius θ) :
    -(k:ℝ) * Real.cot θ ≤ conormal θ (Real.log ∘ Φ) (modelPoint θ x) ↔ 0 ≤ height f x := by
  have hm := mem_disk.mpr hx.le
  have hh : 0 < rescale f x := by
    rw [he hm]
    exact Real.rpow_pos_of_pos (hp _ ((model_bijective n hθ.angle).mapsTo hm)) _
  have hd := (Real.hasDerivAt_log hh.ne').comp_hasFDerivAt x
    (cd2_diff (rescale_regular (hf x hm))).hasFDerivAt
  have hl := hd.const_smul (-(k:ℝ))
  have hs : DifferentiableAt ℝ (fun z => -(k:ℝ) * Real.log (rescale f z)) x :=
    hl.differentiableAt
  simp only [conormal,translate_model,project_stereo]
  rw [disk_fderivWithin_eq (radius_pos hθ.angle) hm hs (log_pull hθ.angle hk hp he),
    show fderiv ℝ (fun z => -(k:ℝ) * Real.log (rescale f z)) x = _ from hl.fderiv]
  change -(k:ℝ) * Real.cot θ ≤ -(k:ℝ) *
    ((rescale f x)⁻¹ * fderiv ℝ (rescale f) x (stereoOblique θ x)) ↔ _
  have hc : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  rw [neg_mul,neg_mul,neg_le_neg_iff,mul_le_mul_iff_right₀ hc,inv_mul_le_iff₀ hh,
    stereoOblique,map_smul,smul_eq_mul,rescale_radial (hf.diff hm),
    scale_rim hθ.angle hx,Real.cot_eq_cos_div_sin]
  have hs' := hθ.sin
  have ht := hθ.cos
  field_simp
  constructor
  · intro h
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1+Real.cos θ) * height f x) (by linarith)
  intro h
  linarith only [mul_nonneg (by linarith : 0 ≤ 1 + Real.cos θ) h]

theorem rankData (hθ : Nonobtuse θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hcv : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ (invRoot k Φ) q b b)
    (hl : ∀ q ∈ unitCap n θ ∩ ground n, -(k:ℝ) * Real.cot θ ≤ conormal θ (Real.log ∘ Φ) q)
    (hs : CapillaryFunction θ σ)
    (hn : ∀ q ∈ unitCap n θ, ∀ b, 0 ≤ tensor θ σ q b b)
    (he : EqOn (roundSigma θ k σ) Φ (unitCap n θ))
    (hf : C2 (radius θ) f) (hF : Represents θ (invRoot k Φ) f)
    (hu : C3 (radius θ) u)
    (hU : Represents θ σ u) : RankData (radius θ) k f u := by
  have hm := (model_bijective n hθ.angle).mapsTo
  have hq (x) (hx : x ∈ disk n (radius θ)) :
      scaledSigma k 0 (tensorMat u x) = Φ (modelPoint θ x) :=
    (hU.sigma hθ.angle hu.c2 hx hkn.le).symm.trans (he (hm hx))
  refine ⟨radius_pos hθ.angle,hθ.radius_le,hk,hkn,hu,hf,?_,?_,
    hU.robin hθ.angle hu.c2 hs,?_,fun x hx => (hp _ (hm hx)).trans_eq (hq x hx).symm,?_⟩
  · intro x hx b
    have hh := hcv _ (hm hx) b
    rw [hF.tensor_eq hθ.angle hf hx] at hh
    exact nonneg_of_mul_nonneg_right hh (scale_pos x)
  · intro x hx
    exact (log_rim hθ hk hp hF hf hx).mp (hl _
      ⟨hm (mem_disk.mpr hx.le),(model_rim hθ.angle).mpr hx⟩)
  · intro x hx
    apply psd_form (tensorMat_symm (hu.c2 x hx))
    intro b
    have hh := hn _ (hm hx) b
    rw [hU.form hθ.angle hu.c2 hx] at hh
    exact nonneg_of_mul_nonneg_right hh (sq_pos_of_pos (scale_pos x))
  intro x hx
  rw [recipSigma,hq x hx,hF hx,Function.comp_apply,invRoot,neg_div]

end CapillaryCM.Round
