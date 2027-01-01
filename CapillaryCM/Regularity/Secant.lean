import CapillaryCM.Regularity.LocalHolder
import CapillaryCM.Green.Slot
import CapillaryLp.Conjugate
import CapillaryCM.Full.Ellipticity

/-! # Linearization between two matrices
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

open DiskSpace
variable {H G D P Q : Mat n}

def blend (k j : ℕ) (H G : Mat n) (i : Fin n) :=
  if i.val < k then (if i.val < j then H else G) else 1

def exchange (k j : ℕ) (H G : Mat n) : DualMat n :=
  if h : j < n then (disc n).toContinuousLinearMap (blend k j H G) ⟨j,h⟩ else 0

def secant (k : ℕ) (H G : Mat n) : DualMat n :=
  ∑ j ∈ Finset.range k, exchange k j H G

theorem exchange_eq {j : ℕ} (hj : j < n) :
    exchange k j H G D = mixedDiscriminant (Function.update (blend k j H G) ⟨j,hj⟩ D) := by
  rw [exchange,dite_eq_left hj,ContinuousMultilinearMap.toContinuousLinearMap_apply,disc_apply]

theorem exchange_sub {j : ℕ} (hj : j < k) (hkn : k ≤ n) :
    exchange k j H G (H-G) =
      mixedDiscriminant (blend k (j+1) H G) - mixedDiscriminant (blend k j H G) := by
  have hn := hj.trans_le hkn
  have he : Function.update (blend k j H G) ⟨j,hn⟩ H = blend k (j+1) H G := by
    funext i
    by_cases hi : i = ⟨j,hn⟩
    · simp [hi,blend,hj]
    have hl : i.val ≠ j := fun hh => hi (Fin.ext hh)
    rw [Function.update_of_ne hi]
    simp only [blend,show i.val < j+1 ↔ i.val < j by omega]
  have hg : G = blend k j H G ⟨j,hn⟩ := by simp [blend,hj]
  have hh : Function.update (blend k j H G) ⟨j,hn⟩ G = blend k j H G :=
    (congrArg (Function.update (blend k j H G) ⟨j,hn⟩) hg).trans (Function.update_eq_self _ _)
  rw [map_sub,exchange_eq hn,exchange_eq hn,he,hh]

theorem secant_sub (hkn : k ≤ n) (H G : Mat n) :
    secant k H G (H-G) = md k H 1 - md k G 1 := by
  change ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (H-G) (secant k H G) = _
  rw [secant,map_sum]
  have hh : blend k k H G = copies n k H 1 := by
    funext i
    by_cases hi : i.val < k <;> simp [blend,copies,hi]
  have hg : blend k 0 H G = copies n k G 1 := by funext i; simp [blend,copies]
  refine Eq.trans (Finset.sum_congr rfl fun j hj => exchange_sub (Finset.mem_range.mp hj) hkn) ?_
  rw [Finset.sum_range_sub (fun j => mixedDiscriminant (blend k j H G)),hh,hg]
  rfl

theorem secant_diag (hkn : k ≤ n) (H : Mat n) :
    secant k H H = (k:ℝ) • slot k H 1 := by
  have he : ∀ j ∈ Finset.range k, exchange k j H H = slot k H 1 := by
    intro j hj
    have hl := Finset.mem_range.mp hj
    ext D
    rw [exchange_eq (hl.trans_le hkn),show blend k j H H = copies n k H 1 by
      funext i; simp [blend,copies]]
    exact slot_at hkn _ _ _ hl
  rw [secant,Finset.sum_congr rfl he,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]

theorem exchange_smooth (k j : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : Mat n × Mat n => exchange k j p.1 p.2) := by
  by_cases hj : j < n
  · let f (z : Mat n × Mat n) (y : Mat n) := exchange k j z.1 z.2 y
    have hc : ContDiff ℝ (m+1) (Function.uncurry f) := by
      have hh : Function.uncurry f = disc n ∘
          (fun p : (Mat n × Mat n) × Mat n => Function.update (blend k j p.1.1 p.1.2) ⟨j,hj⟩ p.2) :=
        funext fun _ => exchange_eq hj
      rw [hh]
      refine (disc n).contDiff.comp (contDiff_pi.mpr fun i => ?_)
      by_cases hi : i = ⟨j,hj⟩
      · simp only [hi,Function.update_self]
        exact contDiff_snd
      simp only [Function.update_of_ne hi,blend]
      by_cases hk : i.val < k
      · simp only [hk,ite_true]
        by_cases hl : i.val < j
        · simp only [hl,ite_true]; exact contDiff_fst.fst
        · simp only [hl,ite_false]; exact contDiff_fst.snd
      simp only [hk,ite_false]
      exact contDiff_const
    have hh : (fun p : Mat n × Mat n => exchange k j p.1 p.2) =
        fun p => fderiv ℝ (f p) 0 :=
      funext fun p => (exchange k j p.1 p.2).hasFDerivAt.fderiv.symm
    rw [hh]
    exact hc.fderiv (g:=fun _ => 0) contDiff_const le_rfl
  simp only [exchange,hj,dite_eq_right,not_false_eq_true]
  exact contDiff_const

theorem secant_smooth (k : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : Mat n × Mat n => secant k p.1 p.2) :=
  ContDiff.sum (fun i _ => exchange_smooth k i)


theorem exchange_mirror (hx : x ≠ 0) {j : ℕ} (hj : j < n)
    (hH : conjugate (mirror x) H = H) (hG : conjugate (mirror x) G = G) (D : Mat n) :
    exchange k j H G (conjugate (mirror x) D) = exchange k j H G D := by
  rw [exchange_eq hj,exchange_eq hj]
  let T := mat (mirror x)
  have he := mixedDiscriminant_mul_left_right (Function.update (blend k j H G) ⟨j,hj⟩ D) Tᵀ T
  rw [det_transpose,← sq,show T.det^2 = 1 from mirror_det hx,one_mul] at he
  rw [← he]
  refine congrArg mixedDiscriminant (funext fun i => ?_)
  by_cases hi : i = ⟨j,hj⟩
  · simp [hi,conjugate_apply,T]
  simp only [Function.update_of_ne hi]
  change blend k j H G i = conjugate (mirror x) (blend k j H G i)
  unfold blend
  split
  · split
    · exact hH.symm
    exact hG.symm
  exact (mirror_one hx).symm

theorem secant_mirror (hkn : k ≤ n) (hx : x ≠ 0)
    (hH : conjugate (mirror x) H = H) (hG : conjugate (mirror x) G = G) (D : Mat n) :
    secant k H G (conjugate (mirror x) D) = secant k H G D := by
  change ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (conjugate (mirror x) D) (secant k H G) =
    ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) D (secant k H G)
  rw [secant,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j hj =>
    exchange_mirror hx ((Finset.mem_range.mp hj).trans_le hkn) hH hG _

theorem secant_elliptic (hk : 1 ≤ k) (hkn : k ≤ n) (hH : H.PosSemidef)
    (hm : 0 < md k H 1) : Elliptic (secant k H H) := by
  intro b hb
  rw [secant_diag hkn]
  change 0 < (k:ℝ) * slot k H 1 (CapillaryLp.outer b b)
  exact mul_pos (by positivity) (FullDisk.slot_pos hk hkn hH PosDef.one hm hb)

theorem Elliptic.smul (h : Elliptic L) (ht : 0 < t) : Elliptic (t • L) :=
  fun a ha => mul_pos ht (h a ha)

end CapillaryCM.Regularity
