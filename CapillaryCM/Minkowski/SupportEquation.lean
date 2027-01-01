import CapillaryCM.Minkowski.Compactness
import CapillaryCM.Rank.Regularity
import CapillaryCM.Surface.Basic

/-! # The support equation in the original coordinates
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

variable {T : ℕ → ℝ} {β : ℝ} {i : ℕ}

open Matrix CapillaryLp.TraceEstimate

variable {H P Q : Mat n} {F : E n → ℝ}


open DiskSpace

structure Prescribed (θ : ℝ) (Φ : E (n+1) → ℝ) (u : E n → ℝ) : Prop
    extends Surface.StrictSupport (radius θ) u where
  equation : ∀ x ∈ disk n (radius θ), (tensorMat u x).det = Φ (modelPoint θ x)

theorem tensor_congr (hr : 0 < R) (hu : C2 R u) (hv : C2 R v) (he : EqOn u v (disk n R))
    (hx : x ∈ disk n R) : tensorMat u x = tensorMat v x := by
  rw [tensorMat,tensorMat,disk_Hess_eq hr hu hv he hx,height,height,he hx,
    disk_deriv_eq hr hx (hu.diff hx) (hv.diff hx) he]

theorem Prescribed.congr (h : Prescribed θ Φ u) (hθ : Angle θ) (hv : C2 (radius θ) v)
    (he : EqOn v u (disk n (radius θ))) : Prescribed θ Φ v := by
  have hr := radius_pos hθ
  have ht := fun {x} (hx : x ∈ disk n (radius θ)) => tensor_congr hr hv h.reg he hx
  refine ⟨⟨hv,?_,fun _ hx => (ht hx).symm ▸ h.pd _ hx⟩,fun x hx => by rw [ht hx,h.equation x hx]⟩
  intro x hx
  have hm := mem_disk.mpr hx.le
  rw [disk_deriv_eq hr hm (hv.diff hm) (h.reg.diff hm) he,he hm,h.robin x hx]

theorem DiskSolution.original (hθ : Angle θ) (h : DiskSolution (radius θ) (data θ Φ) u) :
    Prescribed θ Φ (dilate (radius θ)⁻¹ u) := by
  have hr := radius_pos hθ
  let v := dilate (radius θ)⁻¹ u
  have hv : C2 (radius θ) v := fun _ _ => dilate_reg h.regular.contDiffAt
  have he : dilate (radius θ) v = u := by
    funext x
    change u ((radius θ)⁻¹ • (radius θ • x)) = u x
    rw [inv_smul_smul₀ hr.ne']
  have ht (x : E n) : tensorMat v x = shape (radius θ) u ((radius θ)⁻¹ • x) := by
    have hc : ContDiffAt ℝ 2 v (radius θ • ((radius θ)⁻¹ • x)) :=
      dilate_reg h.regular.contDiffAt
    have hh := shape_dilate hr hc
    rw [he,smul_inv_smul₀ hr.ne'] at hh
    exact hh.symm
  refine ⟨⟨hv,?_,fun x hx => ?_⟩,fun x hx => ?_⟩
  · intro x hx
    rw [dilate_deriv (h.regular.differentiable (by norm_num) _)]
    exact h.robin _ (by rw [norm_smul,hx,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne'])
  · rw [ht]
    exact h.pd _ (shrink_mem hr hx)
  rw [ht,h.det _ (shrink_mem hr hx),data,smul_inv_smul₀ hr.ne']

theorem Prescribed.cubic (h : Prescribed θ Φ u) (hn : 0 < n) (hθ : Angle θ)
    (hc : ContDiffOn ℝ 2 Φ (unitCap n θ)) :
    Regular (radius θ) (Regularity.exponent n) 3 u := by
  have hr := radius_pos hθ
  have h₁ : ContDiffOn ℝ 2 (Φ ∘ modelPoint θ) (disk n (radius θ)) :=
    hc.comp ((Wide.model_smooth n θ).of_le (by simp)).contDiffOn (model_bijective n hθ).mapsTo
  obtain ⟨m,hm,he⟩ := extend_disk (m:=2) hr h₁
  have eq : Regularity.Equation (radius θ) n (fun x => (scale x)⁻¹) (height u) m u := by
    refine ⟨hn,le_rfl,hr,h.reg,h.robin,fun x _ => inv_pos.mpr (scale_pos x),
      fun _ hx => (h.pd _ hx).posSemidef,?_,?_⟩
    · exact fun _ hx => (h.pd _ hx).det_pos.trans_eq ((h.equation _ hx).trans (he hx).symm)
    intro x hx
    rw [md_top]
    exact (h.equation _ hx).trans (he hx).symm
  exact eq.cubic (scale_inv_c3 _ _).c2 (fun _ _ => hm.contDiffAt)

theorem support_exists (hθ : Nonobtuse θ) (hn : 0 < n)
    (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hb : BalancedOnCap θ Φ) :
    ∃ v, Prescribed θ Φ v ∧ ContDiff ℝ 3 v ∧
      Regular (radius θ) (Regularity.exponent n) 3 v := by
  obtain ⟨u,hu⟩ := disk_exists hθ hn hΦ hp hb
  have hh := hu.original hθ.angle
  obtain ⟨v,hv,he,hv'⟩ := (hh.cubic hn hθ.angle hΦ).extension (radius_pos hθ.angle)
    (Regularity.exponent_pos _)
  have hc : ContDiff ℝ 3 v := by simpa using hv
  exact ⟨v,hh.congr hθ.angle (fun _ _ => hc.contDiffAt.of_le (by norm_num)) he,hc,hv'⟩

end CapillaryCM.Minkowski
