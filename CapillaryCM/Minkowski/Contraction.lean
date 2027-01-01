import CapillaryCM.Minkowski.Height

/-! # The linearized determinant equation applied to height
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

open Matrix CapillaryLp.TraceEstimate

variable {H P Q : Mat n} {F : E n → ℝ}


private theorem scalar {w n r R F A d t L : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hR : 0 < R) (hA : 0 < A) (he : w ^ 2 = 1 + r)
    (hd : R * (w^2 / R * d) = w^2 * F / n * ((n * t + (n+2) * (r/w^2) * A) / A))
    (hl : n * L = 2 * r * A) :
    F * (w * (-A - t - 1 / w^2 * L)) / A = -F / w - w * d := by
  field_simp at hd ⊢
  apply mul_left_cancel₀ hn.ne'
  linear_combination hd - F * hl - n * F * A * he

theorem height_contraction (hn : 1 ≤ n) (hR : 0 < R) (hu : Cap R u)
    (hc : ContDiffAt ℝ 3 u x) (hx : x ∈ disk n R)
    (hF : DifferentiableAt ℝ F x) (hf : 0 < F x)
    (he : ∀ y ∈ disk n R, F y ^ n = sigma n u y) :
    linearizedRoot n u x (covMatrix (height u) x) = -F x / w x - w x * fderiv ℝ F x x := by
  have hh := hu.Hess_posDef hx
  have hp := Hess_w_pos x
  have hw := w_pos x
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hm := area_pos hu n hx
  have hl := md_outer (Nat.le_refl n) hh.isHermitian hp.isHermitian x x
  rw [Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,real_inner_self_eq_norm_sq] at hl
  have hd := derivative_of_root hR hn le_rfl hu hc hx hF hf he
  rw [mu,map_smul,smul_eq_mul,D_area hc (Nat.le_refl n),Nat.sub_self,Nat.cast_zero,
    zero_mul,add_zero] at hd
  have hs : ((n.choose n:ℝ) * md n (Hess u x) (Hess w x) / (Hess w x).det) ^
      (1 / (n:ℝ)) = F x := by
    change sigma n u x ^ (1 / (n:ℝ)) = _
    rw [← he _ hx,← Real.rpow_natCast_mul hf.le,mul_one_div_cancel h₀.ne',Real.rpow_one]
  rw [linearizedRoot,rootDirection_eq hn le_rfl hh hp,hs,height_matrix hc,map_smul,smul_eq_mul,
    map_sub,map_sub,map_neg,map_smul,smul_eq_mul,slot_left hn le_rfl]
  exact scalar h₀ hw hR hm (w_sq x) hd hl

end CapillaryCM.Minkowski
