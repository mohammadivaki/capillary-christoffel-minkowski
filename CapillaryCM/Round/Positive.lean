import CapillaryCM.Round.Tangent
import CapillaryLp.ModelSurface

/-! # The cap and the strictly convex case of the support construction -/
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

variable {p d : E (n+1)} {t M δ : ℝ}

theorem Represents.patch_eq (he : Represents θ (capSupport θ Γ ν) u)
    (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) (hu : C2 (radius θ) u)
    (hY : NormalPatch (radius θ) Γ ν Y stereo) :
    EqOn (contact u) Y (disk n (radius θ)) := fun _ hx =>
  (he.contact_inverse hθ h hu hx).trans (patch_inverse hY h hθ hx)

theorem Represents.strict (he : Represents θ (capSupport θ Γ ν) u)
    (hθ : Angle θ) (h : CapillarySurface θ Γ K ν) (hu : C2 (radius θ) u) :
    Strict (radius θ) u := by
  obtain ⟨Y,hY⟩ := parametrization h hθ
  intro x hx b hb
  have hh := hY.second hx hb
  rw [← disk_deriv_eq (radius_pos hθ) hx (contact_diff (hu _ hx))
    (hY.diffY x) (he.patch_eq hθ h hu hY),contact_form (hu _ hx)] at hh
  exact pos_of_mul_pos_right hh (scale_pos x).le

theorem standard_model (hn : 0 < n) (hθ : Angle θ) :
    ∃ v : E n → ℝ, ContDiff ℝ ∞ v ∧ Represents θ (weight θ) v ∧
      Positive (radius θ) v ∧ Robin (radius θ) v ∧ Strict (radius θ) v := by
  have h := unit_surface hn hθ
  obtain ⟨v,hv,he⟩ := Represents.extend (m:=⊤) hθ (support_smooth h hθ)
  have hc : C2 (radius θ) v := fun _ _ => hv.contDiffAt.of_le (by simp)
  have ht : Represents θ (weight θ) v := by
    intro x hx
    have hm := (model_bijective n hθ).mapsTo hx
    rw [he hx,Function.comp_apply,Function.comp_apply,capSupport,← weight_inner hm]
    have hi := normal_inverse h hθ hm
    simp only [translate,add_left_inj] at hi
    rw [hi]
  refine ⟨v,hv,ht,fun x hx => ?_,he.robin hθ hc (lemma_2_2_boundary hθ h),he.strict hθ h hc⟩
  have hh := weight_positive hθ ((model_bijective n hθ).mapsTo hx)
  rw [ht.eq hx] at hh
  exact pos_of_mul_pos_right hh (scale_pos x).le

theorem altitude_min (_hR : 0 < R) (hu : C2 R u) (hp : 0 < u 0)
    (hr : Robin R u) (hs : Strict R u) (hx : x ∈ disk n R) :
    0 ≤ altitude u x := by
  have hc : ContinuousOn (altitude u) (disk n R) :=
    fun _ hy => (altitude_diff (hu _ hy)).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hm⟩ := (disk_compact n R).exists_isMinOn ⟨x,hx⟩ hc
  refine le_trans ?_ (hm hx)
  rcases (mem_disk.mp hy).eq_or_lt with he|hi
  · rw [altitude,height_boundary hr he,mul_zero]
  by_cases hz : y = 0
  · rw [hz,altitude,height_zero]; exact (mul_pos (scale_pos _) hp).le
  have ht : IsLocalMin (altitude u) y :=
    hm.isLocalMin (closedBall_mem_nhds_of_mem (by simpa using hi))
  have hd := altitude_D (hu _ hy) y
  rw [ht.fderiv_eq_zero] at hd
  exact ((mul_neg_of_neg_of_pos (neg_neg_of_pos (scale_pos y)) (hs y hy y hz)).ne hd.symm).elim

theorem altitude_pos (hR : 0 < R) (hu : C2 R u) (hp : 0 < u 0)
    (hr : Robin R u) (hs : Strict R u) (hx : ‖x‖ < R) :
    0 < altitude u x := by
  have hm := mem_disk.mpr hx.le
  refine (altitude_min hR hu hp hr hs hm).lt_of_ne (fun he => ?_)
  by_cases hz : x = 0
  · rw [hz,altitude,height_zero] at he
    exact (mul_pos (scale_pos _) hp).ne he
  have ht : IsLocalMin (altitude u) x := by
    have hh : IsMinOn (altitude u) (disk n R) x := fun y hy =>
      he.symm.le.trans (altitude_min hR hu hp hr hs hy)
    exact hh.isLocalMin (closedBall_mem_nhds_of_mem (by simpa using hx))
  have hd := altitude_D (hu x hm) x
  rw [ht.fderiv_eq_zero] at hd
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (scale_pos x)) (hs x hm x hz)).ne hd.symm

def Wulff (R : ℝ) (u : E n → ℝ) : Set (E (n+1)) :=
  {p | 0 ≤ ⟪p,vertical n⟫ ∧ ∀ x ∈ disk n R, ⟪p,stereo x⟫ ≤ rescale u x}

theorem wulff_strict (hr : 0 < R) (hR : R ≤ 1) (hu : C2 R u) (hp : Positive R u)
    (hb : Robin R u) (hs : Strict R u) (hx : x ∈ disk n R) :
    contact u x ∈ Wulff R u := by
  refine ⟨?_,fun _ hy => planes_strict hr hR hu hs hx hy⟩
  rw [contact,vertical_component]
  exact altitude_min hr hu (hp 0 (zero_mem_disk _ hr.le)) hb hs hx

end CapillaryCM.Round
