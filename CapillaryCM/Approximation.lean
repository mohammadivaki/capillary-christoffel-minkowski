import CapillaryCM.Center.Entropy
import CapillaryLp.RankEquation
import CapillaryLp.Extension
import CapillaryLp.TranslatedCap
import CapillaryLp.RankOne

import CapillaryLp.ReflectedLimit

/-! # The strictly convex approximations in Theorem 4.4 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {t s : ℝ} {a b z : E n}

theorem weak_combo (hu : Cap R u) (hv : ConvexRobin R v)
    (hs : 0 < s) (ht : 0 ≤ t) : Cap R (s • u + t • v) := by
  have hc : C2 R (s • u) := fun _ hx => contDiffAt_const.smul (hu.reg _ hx)
  have hd : C2 R (t • v) := fun _ hx => contDiffAt_const.smul (hv.reg.c2 _ hx)
  refine ⟨fun _ hx => (hc _ hx).add (hd _ hx),?_,?_⟩
  · intro x hx c hc'
    rw [D2_add (hc _ hx) (hd _ hx),D2_smul (hu.reg _ hx),D2_smul (hv.reg.c2 _ hx)]
    exact add_pos_of_pos_of_nonneg (mul_pos hs (hu.pos x hx c hc'))
      (mul_nonneg ht (hv.nn x hx c))
  · intro x hx
    have hm := mem_disk.mpr hx.le
    simp [fderiv_add (hc.diff hm) (hd.diff hm),fderiv_const_smul (hu.reg.diff hm),
      fderiv_const_smul (hv.reg.c2.diff hm),hu.robin _ hx,hv.robin _ hx]

def join (R : ℝ) (u : E n → ℝ) (t : ℝ) := (1-t) • model R + t • u

theorem join_zero (R : ℝ) (u : E n → ℝ) : join R u 0 = model R := by simp [join]
theorem join_one (R : ℝ) (u : E n → ℝ) : join R u 1 = u := by simp [join]

theorem join_pos (hR : 0 < R) (hu : Positive R u) (ht : t ∈ Icc (0:ℝ) 1) :
    Positive R (join R u t) := by
  intro x hx
  rcases ht.2.lt_or_eq with hh|hh
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hh) (model_pos hR x))
      (mul_nonneg ht.1 (hu x hx).le)
  rw [hh,join_one]
  exact hu x hx

theorem join_strict (hu : ConvexRobin R u) (ht : t ∈ Ico (0:ℝ) 1) :
    Cap R (join R u t) := weak_combo (model_cap n R) hu (sub_pos.mpr ht.2) ht.1

theorem base_body (R : ℝ) (u : E n → ℝ) :
    Center.base R u = {a | (a,0) ∈ body R u} := by
  ext a
  simp [Center.base,body,plane]

theorem compact_body (hR : 0 < R) (hu : C2 R u) : IsCompact (body R u) := by
  apply ((Center.base_compact hR hu.cont).prod (isCompact_Icc (a:=0) (b:=u 0))).of_isClosed_subset
    (body_closed R u)
  intro p hp
  refine ⟨fun x hx => (le_add_of_nonneg_right hp.1).trans (hp.2 x hx),hp.1,?_⟩
  simpa [plane] using hp.2 0 (zero_mem_disk n hR.le)

def weakSolid (R : ℝ) (u : E n → ℝ) : Solid (n+1) := by
  classical
  exact if h : 0 < R ∧ C2 R u ∧ Positive R u then
    ⟨ambient n '' body R u,(body_convex R u).linear_image (ambient n).toLinearEquiv.toLinearMap,
      (compact_body h.1 h.2.1).image (ambient n).continuous,
      (body_interior h.1 h.2.1 h.2.2).mono interior_subset |>.image _⟩
    else 0

def weakBase (R : ℝ) (u : E n → ℝ) : Solid n := by
  classical
  exact if h : 0 < R ∧ C2 R u ∧ Positive R u then
    ⟨Center.base R u,Center.base_convex R u,Center.base_compact h.1 h.2.1.cont,
      ⟨0,fun x hx => by rw [inner_zero_left]; exact (h.2.2 _ hx).le⟩⟩
    else 0

theorem weakSolid_set (hR : 0 < R) (hu : C2 R u) (hp : Positive R u) :
    (weakSolid R u : Set (E (n+1))) = ambient n '' body R u := by
  rw [weakSolid,dite_eq_left ⟨hR,hu,hp⟩]
  rfl

theorem weakSolid_mem {p : Space n} (hR : 0 < R) (hu : C2 R u) (hp : Positive R u) :
    ambient n p ∈ weakSolid R u ↔ p ∈ body R u := by
  change ambient n p ∈ (weakSolid R u : Set (E (n+1))) ↔ _
  rw [weakSolid_set hR hu hp]
  exact ⟨by rintro ⟨y,hy,he⟩; rwa [← (ambient n).injective he],mem_image_of_mem _⟩

theorem weakBase_set (hR : 0 < R) (hu : C2 R u) (hp : Positive R u) :
    (weakBase R u : Set (E n)) = Center.base R u := by
  rw [weakBase,dite_eq_left ⟨hR,hu,hp⟩]
  rfl

theorem weakSolid_strict (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) (hp : Positive R u) :
    weakSolid R u = solid R u := by
  apply ConvexBody.ext
  rw [weakSolid_set hR hu.reg hp,coe_solid hn hR hu]

theorem join_right {c : ℝ} (hc : 0 < c)
    (hu : ∀ x ∈ disk n R, model R x ≤ c * u x)
    (ht : t ∈ Ico (0:ℝ) 1) (hx : x ∈ disk n R) :
    (t+(1-t)*c)⁻¹ * join R u t x ≤ u x := by
  have hh : 0 < t + (1-t)*c := add_pos_of_nonneg_of_pos ht.1
    (mul_pos (sub_pos.mpr ht.2) hc)
  rw [inv_mul_le_iff₀ hh]
  change (1-t)*model R x + t*u x ≤ _
  linarith only [mul_le_mul_of_nonneg_left (hu x hx) (sub_nonneg.mpr ht.2.le)]

theorem join_left (hR : 0 < R) (ht : t ∈ Ico (0:ℝ) 1) (u : E n → ℝ) (x : E n) :
    t * u x ≤ join R u t x :=
  le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2.le) (model_pos hR x).le)

theorem model_dominated (hu : C2 R u) (hp : Positive R u) :
    ∃ c > (0:ℝ), ∀ x ∈ disk n R, model R x ≤ c * u x := by
  obtain ⟨c,hc⟩ := (disk_compact n R).bddAbove_image
    ((model_cap n R).reg.cont.div hu.cont (fun x hx => (hp x hx).ne'))
  exact ⟨max 1 c,zero_lt_one.trans_le (le_max_left _ _),fun x hx =>
    (div_le_iff₀ (hp x hx)).mp ((hc ⟨x,hx,rfl⟩).trans (le_max_right _ _))⟩

end CapillaryCM
