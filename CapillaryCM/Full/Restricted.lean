import CapillaryCM.Full.MomentSpaces
import CapillaryCM.Kernel

/-! # The linearized operator on the moment subspaces

Self-adjointness places its image in B₂. Lemma 5.4 implies injectivity
on B₁. Testing the auxiliary equation against each horizontal function
shows that the solution already belongs to B₁.
-/
noncomputable section

open MeasureTheory Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.FullDisk

open CapillaryLp.DiskSpace
open Matrix
open scoped Matrix.Norms.Elementwise

variable {n k : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}
    {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

open CapillaryCM (Balanced Steiner steiner_iff momentWeight momentWeight_cont)


theorem image_linear (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Strict u) (hw : Strict w₀) (v : Solution n R α) :
    linearization k u w₀ v ∈ codomain n R α := by
  apply mem_codomain.mpr
  apply ((CapillaryCM.balanced_slot hR hk hkn hu.cap hu.pos hw.cap (lift_c2 hR v)
    (lift_robin hR _)).smul (k:ℝ)).congr
  intro x hx
  rw [raw_apply _ hx,linearization_apply hR hkn hu.pos]
  rfl

def restricted (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀) :
    B₁ n R α →L[ℝ] B₂ n R α :=
  ((linearization k u w₀).comp (domain n R α).subtypeL).codRestrict (codomain n R α)
    (fun v => image_linear hR hk hkn hu hw v.val)

theorem restricted_injective (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Strict u) (hw : Strict w₀)
    (hker : CapillaryCM.HorizontalKernel R k (lift u) (lift w₀)) :
    Function.Injective (restricted hR hk hkn hu hw) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply Subtype.ext
  apply solution_ext hR
  change EqOn (lift v.val) (lift (0 : Solution n R α)) _
  rw [map_zero]
  apply (mem_domain.mp v.property).linear_zero hR
    (fderiv ℝ (lift v.val) 0)
  apply hker _ (lift_c2 hR _) (lift_robin hR _)
  intro x hx
  let p : disk n R := ⟨x,hx⟩
  have he : (linearization k u w₀ v.val).val p = 0 :=
    congrArg (fun y : B₂ n R α => y.val.val p) hv
  rw [linearization_apply hR hkn hu.pos] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

theorem solve_balanced (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀)
    (f : B₂ n R α) : ∃ v ∈ domain n R α, linearization k u w₀ v = f.val := by
  obtain ⟨v,hv⟩ := (corrected_isomorphism hR hα ha hk hkn hu hw).2 f.val
  let g := linearization k u w₀ v
  let L := CapillaryCM.firstMoment R (lift v)
  have he : EqOn (raw f.val.val) (raw g.val + ⇑L) (disk n R) := by
    intro x hx
    rw [raw_apply _ hx,← hv,Pi.add_apply,raw_apply _ hx]
    change g.val ⟨x,hx⟩ + (horizontalMoment (n:=n) R hα ha.le v).val ⟨x,hx⟩ = _
    rw [horizontalMoment_apply]
  have hz := (mem_codomain.mp (image_linear hR hk hkn hu hw v)).rigid hR (raw_cont _) L
    ((mem_codomain.mp f.property).congr he)
  have hs := CapillaryCM.steiner_of_firstMoment hR (lift_c2 hR v).cont hz
  refine ⟨v,mem_domain.mpr hs,Subtype.ext (HolderSpace.ext fun p => ?_)⟩
  have he' := he p.2
  rw [Pi.add_apply,hz p.2,Pi.zero_apply,add_zero,raw_coe,raw_coe] at he'
  exact he'.symm

/-- The compatibility condition for the Robin problem is orthogonality
to the horizontal functions. The solution may be chosen in B₁. -/
theorem range_iff_balanced (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀) (f : Target n R α) :
    (∃ v ∈ domain n R α, linearization k u w₀ v = f) ↔ Balanced R (raw f.val) := by
  constructor
  · rintro ⟨v,_,rfl⟩
    exact mem_codomain.mp (image_linear hR hk hkn hu hw v)
  intro hf
  exact solve_balanced hR hα ha hk hkn hu hw ⟨f,mem_codomain.mpr hf⟩

theorem linearization_linear (hR : 0 < R) (hkn : k ≤ n) (hu : Strict u)
    (w₀ : Solution n R α) (L : E n →L[ℝ] ℝ) (he : EqOn (lift v) L (disk n R)) :
    linearization k u w₀ v = 0 := by
  apply Subtype.ext
  apply HolderSpace.ext
  intro p
  rw [linearization_apply hR hkn hu.pos,mixedVariation,
    disk_Hess_eq hR (lift_c2 hR v) (CapillaryCM.linear_c2 R _) he p.2,
    linear_hess,map_zero,mul_zero]
  rfl

theorem restricted_bijective (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Strict u) (hw : Strict w₀)
    (hker : CapillaryCM.HorizontalKernel R k (lift u) (lift w₀)) :
    Function.Bijective (restricted hR hk hkn hu hw) := by
  refine ⟨restricted_injective hR hk hkn hu hw hker,fun f => ?_⟩
  obtain ⟨v,hs,hv⟩ := (range_iff_balanced hR hα ha hk hkn hu hw f.val).mpr
    (mem_codomain.mp f.property)
  exact ⟨⟨v,hs⟩,Subtype.ext hv⟩

end CapillaryLp.FullDisk
