import CapillaryCM.Regularity.Pair
import CapillaryLp.Correction

/-! # The reflected equation
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM.Regularity

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}

open TauCeti Matrix
open scoped NNReal ENNReal Matrix.Norms.Elementwise
variable {B r s t : ℝ} {a b z : E n} {α β : ℝ≥0} {p : ℝ≥0∞}
    {L : DualMat n} {A : Mat n} {F : E n → DualMat n}

open DiskSpace EK
variable {c d m : E n → ℝ}

theorem shrink_strict (hR : 0 < R) (x : E n) : 0 < shrink R x := by
  unfold shrink glue
  split
  · exact one_pos
  exact inv_pos.mpr (q_pos hR (outer_ne hR (show x ∈ DiskSpace.outer n R from le_of_not_ge ‹_›)))

theorem correction_lip (hR : 0 < R) (hu : C2 R u) (hr : Robin R u) :
    Holds 1 (correction R u) (disk n (2*R)) := by
  have hh (x) (hx : x ∈ disk n R) : ContDiffAt ℝ 1 (height u) x :=
    ((hu x hx).of_le (by norm_num)).sub
      (((hu x hx).fderiv_right (by norm_num)).clm_apply contDiffAt_id)
  apply glue_holds hR (holds_c1 le_rfl (disk_compact _ _) fun _ _ => contDiffAt_const)
  · obtain ⟨_,hi⟩ := annulus_inv_lip n hR
    exact (holds_c1 le_rfl (disk_compact n R) (f:=fun x => height u x * (2/R^2))
      (fun x hx => (hh _ hx).mul contDiffAt_const)).pre hi (annulus_maps n hR)
  intro x hx
  simp [invPt_rim hR hx,height,hr _ hx]

def reflectedScale (R : ℝ) (c : E n → ℝ) (x : E n) := c (EK.foot R x) / shrink R x

def reflectedZero (R : ℝ) (c d u : E n → ℝ) (x : E n) :=
  d (EK.foot R x) - reflectedScale R c x * correction R u x

theorem reflect_curvature (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (c d : E n → ℝ) (x : E n) :
    curvature (reflectedScale R c) (reflectedZero R c d u) (kelvin R u) x =
      reflect R (curvature c d u) x := by
  rw [curvature,kelvin_formula hR hu hr,smul_add,smul_smul,smul_smul,reflectedZero,sub_smul,
    add_assoc,add_sub_cancel,show reflectedScale R c x * shrink R x = c (EK.foot R x) from
      div_mul_cancel₀ _ (shrink_strict hR x).ne']
  unfold reflect EK.foot glue
  split
  · rfl
  · have hn := outer_ne hR (show x ∈ DiskSpace.outer n R from le_of_not_ge ‹_›)
    simp only [curvature,map_add,map_smul,mirror_one hn]

theorem reflect_identity (hR : 0 < R) (x : E n) :
    reflect R (fun _ => (1:Mat n)) x = 1 := by
  unfold reflect glue
  split
  · rfl
  exact mirror_one (outer_ne hR (show x ∈ DiskSpace.outer n R from le_of_not_ge ‹_›))

theorem reflect_equation (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (he : ∀ x ∈ disk n R, md k (curvature c d u x) 1 = m x) (x : E n) :
    md k (curvature (reflectedScale R c) (reflectedZero R c d u) (kelvin R u) x) 1 =
      m (EK.foot R x) := by
  rw [reflect_curvature hR hu hr,← reflect_identity hR x,reflect_md hR,he _ (foot_mem hR x)]

theorem reflected_lip (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (hc : Holds 1 c (disk n R)) (hd : Holds 1 d (disk n R)) :
    Holds 1 (reflectedScale R c) (disk n (2*R)) ∧
    Holds 1 (reflectedZero R c d u) (disk n (2*R)) := by
  obtain ⟨_,hf⟩ := foot_lip n hR
  obtain ⟨_,hs⟩ := shrink_lip n hR
  have hm : MapsTo (EK.foot R) (disk n (2*R)) (disk n R) := fun _ _ => foot_mem hR _
  have ha : Holds 1 (reflectedScale R c) (disk n (2*R)) :=
    ((hc.pre hf hm).prod (lip_holds le_rfl hs)).comp (g:=fun p => p.1 / p.2)
      one_pos (disk_compact _ _) (fun x _ => contDiffAt_fst.div contDiffAt_snd
        (shrink_strict hR x).ne')
  exact ⟨ha,((hd.pre hf hm).prod (ha.prod (correction_lip hR hu hr))).comp
    (g:=fun p => p.1 - p.2.1 * p.2.2) one_pos (disk_compact _ _)
    (fun _ _ => contDiffAt_fst.sub (contDiffAt_snd.fst.mul contDiffAt_snd.snd))⟩

end CapillaryCM.Regularity
