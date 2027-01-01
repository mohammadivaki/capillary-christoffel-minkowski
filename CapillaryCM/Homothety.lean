import CapillaryLp.SolidBoundary
import CapillaryLp.MixedForm

/-! # Dilations and horizontal translations of capillary bodies
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {c : ℝ} {a : E n} {U V : Caps n R}

def Homothetic (K K' : Solid (n+1)) : Prop :=
  ∃ (c : ℝ) (p : E (n+1)), 0 < c ∧ p ∈ ground n ∧
    (K' : Set (E (n+1))) = (fun q => c • q + p) '' (K : Set (E (n+1)))

theorem body_scaled_mem (hc : 0 < c)
    (he : ∀ x ∈ disk n R, v x = c * u x + ⟪a,x⟫) (z : Space n) :
    c • z + (a,0) ∈ body R v ↔ z ∈ body R u := by
  have hh (x : E n) (hx : x ∈ disk n R) :
      plane (c • z + (a,0)) x ≤ v x ↔ plane z x ≤ u x := by
    rw [he x hx,plane_add,plane_smul,show plane (a,0) x = ⟪a,x⟫ by simp [plane],
      add_le_add_iff_right,mul_le_mul_iff_right₀ hc]
  have hv : 0 ≤ (c • z + (a,0)).2 ↔ 0 ≤ z.2 := by
    change 0 ≤ c * z.2 + 0 ↔ _
    rw [add_zero,mul_nonneg_iff_of_pos_left hc]
  exact and_congr hv (forall_congr' fun x => forall_congr' fun hx => hh x hx)

theorem solid_dilate (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hc : 0 < c) (he : ∀ x ∈ disk n R, v x = c * u x + ⟪a,x⟫) :
    (solid R v : Set (E (n+1))) =
      (fun p => c • p + horizontal a) '' (solid R u : Set (E (n+1))) := by
  have hh (z : Space n) :
      c • ambient n z + horizontal a ∈ solid R v ↔ ambient n z ∈ solid R u := by
    rw [horizontal,← map_smul,← map_add,mem_solid hn hR hv,body_scaled_mem hc he,
      mem_solid hn hR hu]
  ext p
  constructor
  · intro hp
    obtain ⟨z,hz⟩ := (ambient n).surjective (c⁻¹ • (p - horizontal a))
    have h : c • ambient n z + horizontal a = p := by
      rw [hz,smul_inv_smul₀ hc.ne',sub_add_cancel]
    exact ⟨_,(hh z).mp (h.symm ▸ hp),h⟩
  rintro ⟨q,hq,rfl⟩
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  exact (hh z).mpr hq

theorem support_dilate (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hc : 0 < c) (he : (solid R v : Set (E (n+1))) =
      (fun p => c • p + horizontal a) '' (solid R u : Set (E (n+1)))) :
    ∀ x ∈ disk n R, v x = c * u x + ⟪a,x⟫ := by
  intro x hx
  have h₁ := solid_patch hn hR hu
  have h₂ := solid_patch hn hR hv
  have ht (z : Space n) : ambient n (c • z + (a,0)) = c • ambient n z + horizontal a := by
    rw [map_add,map_smul,horizontal]
  have hp (z : Space n) : plane (c • z + (a,0)) x = c * plane z x + ⟪a,x⟫ := by
    rw [plane_add,plane_smul]
    simp [plane]
  apply le_antisymm
  · obtain ⟨q,hq,hq'⟩ := he.subset (h₂.mem _ hx)
    obtain ⟨z,rfl⟩ := (ambient n).surjective q
    have hz : c • z + (a,0) = point v x :=
      (ambient n).injective ((ht z).trans hq')
    rw [← plane_point_self v x,← hz,hp]
    exact add_le_add (mul_le_mul_of_nonneg_left (h₁.le z hq x hx) hc.le) le_rfl
  have hh := h₂.le (c • point u x + (a,0)) (he.symm.subset ⟨_,h₁.mem _ hx,(ht _).symm⟩) x hx
  rwa [hp,plane_point_self] at hh

theorem solid_homothetic_iff (hn : 0 < n) (hR : 0 < R) (U V : Caps n R) :
    Homothetic (solid R U.val) (solid R V.val) ↔
      ∃ (c : ℝ) (L : E n →L[ℝ] ℝ), 0 < c ∧ EqOn V.val (c • U.val + ⇑L) (disk n R) := by
  constructor
  · rintro ⟨c,p,hc,hp,he⟩
    obtain ⟨⟨a,t⟩,rfl⟩ := (ambient n).surjective p
    have ht : t = 0 := (vertical_component (a,t)).symm.trans hp
    subst t
    exact ⟨c,innerSL ℝ a,hc,fun x hx =>
      support_dilate hn hR U.property V.property hc (a:=a) he x hx⟩
  rintro ⟨c,L,hc,he⟩
  obtain ⟨a,rfl⟩ := (InnerProductSpace.toDual ℝ (E n)).surjective L
  exact ⟨c,horizontal a,hc,vertical_component (a,0),
    solid_dilate hn hR U.property V.property hc (fun _ hx => he hx)⟩

end CapillaryCM
