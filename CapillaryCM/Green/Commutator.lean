import CapillaryCM.Green.Slot
import CapillaryCM.Green.Codazzi

/-! # The first variation under a change of frame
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
open scoped Matrix.Norms.Elementwise

variable {H P D G : Mat n}

def spin (G H : Mat n) (t : ℝ) := ((1:Mat n) + t • G) * H * (1 + t • (-G))

@[simp] theorem spin_zero (G H : Mat n) : spin G H 0 = H := by simp [spin]

@[simp] theorem commutator_one (G : Mat n) : commutator G 1 = 0 := by simp [commutator]

theorem spin_deriv (G H : Mat n) : HasDerivAt (spin G H) (commutator G H) 0 := by
  apply (Jet.poly H (commutator G H) (G*H*(-G))).first.congr_of_eventuallyEq
  filter_upwards with t
  rw [spin,commutator,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,smul_add,
    smul_smul,sq,sub_eq_add_neg,smul_add,Matrix.mul_neg]
  abel

theorem slot_spin (hn : 0 < n) (k : ℕ) (H D G : Mat n) (t : ℝ) :
    slot k (spin G H t) (spin G 1 t) (spin G D t) =
      (spin G 1 t).det * newton k H D := by
  let L := (1:Mat n) + t • G
  let N := (1:Mat n) + t • (-G)
  rw [newton,slot_apply hn,slot_apply hn,show (spin G 1 t).det = L.det * N.det by
    rw [spin,Matrix.mul_one,det_mul],← mixedDiscriminant_mul_left_right]
  refine congrArg mixedDiscriminant (funext fun i => ?_)
  by_cases hi : i = ⟨0,hn⟩
  · rw [hi,Function.update_self,Function.update_self]
    rfl
  simp only [Function.update_of_ne hi,copies]
  split <;> rfl

theorem spin_det (G : Mat n) : HasDerivAt (fun t => (spin G 1 t).det) 0 0 := by
  have hc : ContDiff ℝ 1 (Matrix.det (n:=Fin n) (R:=ℝ)) := by
    refine contDiff_iff_contDiffAt.mpr fun H => ?_
    have ht : ContDiffAt ℝ 1 (fun X : Mat n => md n X X) H := md_cd contDiffAt_id contDiffAt_id n
    simpa only [md_self] using ht
  have he := ((hc.differentiable (by simp) (spin G 1 0)).hasFDerivAt).comp_hasDerivAt
    (0:ℝ) (spin_deriv G 1)
  simpa only [Function.comp_def,commutator_one,map_zero] using! he

theorem spin_newton (hk : 1 ≤ k) (hkn : k ≤ n) (G H : Mat n) :
    HasDerivAt (fun t => slot k (spin G H t) (spin G 1 t))
      (dNewton k H (commutator G H)) 0 := by
  let F := fun p : Mat n × Mat n => slot k p.1 p.2
  let D := fderiv ℝ F (H,1) (commutator G H,0)
  have hc (p) := (slot_pair_reg hk hkn p).differentiableAt (by simp)
  have hh : HasDerivAt (fun t => slot k (spin G H t) (spin G 1 t)) D 0 := by
    have hd := (hc (spin G H 0,spin G 1 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((spin_deriv G H).prodMk (spin_deriv G 1))
    simpa only [Function.comp_def,spin_zero,commutator_one,D,F] using! hd
  have hd : HasDerivAt (fun t => newton k (spin G H t)) D 0 := by
    have he := (hc (spin G H 0,1)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((spin_deriv G H).prodMk (hasDerivAt_const (0:ℝ) (1:Mat n)))
    simpa only [Function.comp_def,spin_zero,D,F,newton] using! he
  have he : HasDerivAt (fun t => newton k (spin G H t)) (dNewton k H (commutator G H)) 0 := by
    have ht := ((newton_reg hk hkn (spin G H 0)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt (0:ℝ) (spin_deriv G H)
    simpa only [Function.comp_def,spin_zero,dNewton] using! ht
  exact hh.congr_deriv (hd.unique he)

theorem dNewton_commutator (hk : 1 ≤ k) (hkn : k ≤ n) (H G D : Mat n) :
    dNewton k H (commutator G H) D + newton k H (commutator G D) = 0 := by
  have hd := (spin_newton hk hkn G H).clm_apply (spin_deriv G D)
  have hh := hd.unique (((spin_det G).mul_const (newton k H D)).congr_of_eventuallyEq
    (Eventually.of_forall (slot_spin (by omega) k H D G)))
  simpa only [spin_zero,zero_mul,newton] using! hh

end CapillaryCM.Round
