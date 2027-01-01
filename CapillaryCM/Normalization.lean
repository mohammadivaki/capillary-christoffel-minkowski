import CapillaryCM.Path
import CapillaryCM.Steiner
import CapillaryLp.DataBranch

/-! # Representatives modulo horizontal translations -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace CapillaryCM

open CapillaryLp

variable {n k : ℕ} {R : ℝ} {u v w₀ g f : E n → ℝ} {x y : E n}


variable {φ : E n → ℝ} {a : E n}

structure Solution (R : ℝ) (k : ℕ) (φ u : E n → ℝ) : Prop where
  smooth : Smooth R u
  cap : Cap R u
  equation : EqOn (sigma k u) φ (disk n R)

structure Normalized (R : ℝ) (k : ℕ) (φ u : E n → ℝ) : Prop extends Solution R k φ u where
  steiner : Steiner R u

def Attained (R : ℝ) (k : ℕ) (φ : E n → ℝ) : Prop := ∃ u, Normalized R k φ u

theorem area_eq_iff (hkn : k ≤ n) :
    area k u x = weight k 0 φ x ↔ sigma k u x = φ x := by
  have h : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hp := (Hess_w_pos x).det_pos
  rw [sigma,weight,Real.rpow_zero,mul_one,eq_div_iff h.ne',div_eq_iff hp.ne',mul_comm (area _ _ _),
    mul_comm (Hess w x).det]

theorem Solution.area_eq (h : Solution R k φ u) (hkn : k ≤ n) :
    EqOn (area k u) (weight k 0 φ) (disk n R) :=
  fun _ hx => (area_eq_iff hkn).mpr (h.equation hx)

theorem Solution.translate (h : Solution R k φ u) (L : E n →L[ℝ] ℝ) :
    Solution R k φ (u-⇑L) := by
  refine ⟨fun _ hx => (h.smooth _ hx).sub L.contDiff.contDiffAt,h.cap.sub_linear _,?_⟩
  intro x hx
  rw [← h.equation hx,sigma,sigma,area,area,mixedHess,mixedHess,
    Hess_sub (h.cap.reg _ hx) L.contDiff.contDiffAt,linear_hess,sub_zero]

theorem Solution.normalize (h : Solution R k φ u) (hn : 0 < n) (hR : 0 < R) :
    Attained R k φ := by
  obtain ⟨L,_,hs⟩ := steiner_exists hn hR h.cap
  exact ⟨_,h.translate L,hs⟩

theorem Normalized.pos (h : Normalized R k φ u) (hn : 0 < n) (hR : 0 < R) :
    Positive R u := steiner_positive hn hR h.cap h.steiner

theorem Solution.of_solves (h : Solves R k 1 φ u) (hs : Smooth R u) :
    Solution R k φ u := by
  refine ⟨hs,h.cap,fun x hx => ?_⟩
  simpa only [sub_self,Real.rpow_zero,one_mul] using h.eqn x hx

theorem Solution.necessary (h : Solution R k φ u) (hR : 0 < R) (hk : 1 ≤ k)
    (hkn : k ≤ n) : MomentCondition R φ := by
  obtain ⟨v,hn⟩ := h.normalize (by omega) hR
  have hp := hn.pos (by omega) hR
  have hb := balanced_mixed hR hk hkn hn.cap hp (model_cap n R)
  apply (hb.smul (n.choose k:ℝ)).congr
  intro x hx
  dsimp only
  rw [Pi.smul_apply,smul_eq_mul,mixedHess,Hess_model,← hn.equation hx,sigma,area,mixedHess]
  field_simp [(Hess_w_pos x).det_pos.ne']

theorem Normalized.c4 (h : Normalized R k φ u) : C4 R u :=
  fun _ hx => (h.smooth _ hx).of_le (by simp)

theorem Normalized.solves (h : Normalized R k φ u) (hn : 0 < n) (hR : 0 < R) :
    Solves R k 1 φ u := by
  refine ⟨h.cap,h.pos hn hR,fun x hx => ?_⟩
  rw [h.equation hx,sub_self,Real.rpow_zero,one_mul]

theorem Attained.congr (hh : Attained R k f) (he : EqOn f g (disk n R)) :
    Attained R k g := by
  obtain ⟨u,h⟩ := hh
  exact ⟨u,⟨h.smooth,h.cap,h.equation.trans he⟩,h.steiner⟩

end CapillaryCM
