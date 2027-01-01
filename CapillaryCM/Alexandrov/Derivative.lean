import CapillaryCM.Alexandrov.Mixed

/-! # Differentiating a discriminant with one fixed entry
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix Function CapillaryCM.Round

variable {H G D Y : Mat n}

open Finset

theorem two_deriv (hm : 1 ≤ m) (hmn : m < n) (H D Y : Mat n) :
    (disc n).linearDeriv (update (copies n (m+1) H 1) ⟨0,by omega⟩ D)
      (update (copies n (m+1) Y 0) ⟨0,by omega⟩ 0) =
      (m:ℝ) * two m H D Y := by
  let z : Fin n := ⟨0,by omega⟩
  let U := update (copies n (m+1) H 1) z D
  let V := update (copies n (m+1) Y 0) z 0
  let J := univ.filter (fun i : Fin n => i.val < m+1)
  let S := J.erase z
  have hc : S.card = m := by
    rw [show S = J.erase z from rfl,card_erase_of_mem (by simp [J,z])]
    have hj : J.card = m+1 := card_initial hmn
    omega
  have he (i : Fin n) : disc n (update U i (V i)) = if i ∈ S then two m H D Y else 0 := by
    split
    next hi =>
      obtain ⟨hz,hi⟩ := mem_erase.mp hi
      have h0 : 0 < i.val := Nat.pos_of_ne_zero (fun e => hz (Fin.ext e))
      have ht : i.val < m+1 := (mem_filter.mp hi).2
      have hv : V i = Y := by simp [V,update_of_ne hz,copies,ht]
      rw [hv,disc_apply]
      exact two_update hm hmn H D Y h0 (by omega)
    next hi =>
      have hz : V i = 0 := by
        by_cases he : i = z
        · simp [he,V]
        have hv : ¬ i.val < m+1 := fun ht => hi (mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)
        simp [V,update_of_ne he,copies,hv]
      exact (disc n).map_coord_zero i (by rw [update_self,hz])
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change ∑ i, disc n (update U i (V i)) = _
  simp_rw [he]
  rw [sum_ite_mem,Finset.univ_inter,sum_const,hc,nsmul_eq_mul]

theorem two_hasDeriv (hm : 1 ≤ m) (hmn : m < n) {U : ℝ → Mat n} (hu : HasDerivAt U Y t)
    (D : Mat n) : HasDerivAt (fun r => newton (m+1) (U r) D)
      ((m:ℝ) * two m (U t) D Y) t := by
  let z : Fin n := ⟨0,by omega⟩
  have hv : HasDerivAt (fun r => update (copies n (m+1) (U r) 1) z D)
      (update (copies n (m+1) Y 0) z 0) t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    by_cases hz : i = z
    · simp only [hz,update_self]; exact hasDerivAt_const _ _
    simp only [update_of_ne hz,copies]
    by_cases hi : i.val < m+1
    · simp only [hi,ite_true]; exact hu
    simp only [hi,ite_false]
    exact hasDerivAt_const _ _
  rw [← two_deriv hm hmn]
  simp_rw [newton,slot_apply (by omega : 0 < n)]
  exact ((disc n).hasFDerivAt _).comp_hasDerivAt t hv

theorem two_cont (m : ℕ) :
    Continuous (fun p : Mat n × Mat n × Mat n => two m p.1 p.2.1 p.2.2) := by
  refine ((disc n).contDiff (n:=1)).continuous.comp (f:=fun p : Mat n × Mat n × Mat n =>
    mdTuple p.2.1 p.2.2 (tailMatrices m p.1)) ?_
  refine continuous_pi fun i => ?_
  simp only [mdTuple,tailMatrices,copies]
  split
  · fun_prop
  split
  · fun_prop
  split <;> fun_prop

end CapillaryCM.Alexandrov
