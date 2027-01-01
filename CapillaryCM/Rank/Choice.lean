import CapillaryCM.Rank.Ellipticity

/-! # Choosing the coefficient of the exponential in Step 2

Since the lower test is −εw, we dominate the absolute first derivative
with the sign needed for this test. The negative quadratic term in α
still dominates the linear terms.
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

def StrictTest (k : ℕ) (u : E n → ℝ) (C A R : ℝ) :=
  ∀ x : E n, R/2 ≤ ‖x‖ → ‖x‖ ≤ R →
    C * (test A R x + gradientLength (test A R) x) <
      linear k u x (sphericalHessian (test A R) x)

/-- The estimate after factoring out the exponential. The trace bound is
nΛ and the lower ellipticity constant is λ. -/
theorem annulus_bound {l L s d q t v : ℝ} (hl : 0 < l) (hL : 0 ≤ L)
    (hs : 0 < s) (hd : s ≤ d) (hq : 0 ≤ q ∧ q ≤ 1) (ht : t ≤ L) (hv : l ≤ v)
    (hA : 0 < A) (he : 0 ≤ A^2 * (4*s^2*l) - A * (2*l + 2*L)) :
    A^2 * (4*s^2*l) - A * (2*l + 2*L) ≤
      (4*A^2*d^2 - 2*A + 2*A*q) * v - 2*A*q*t := by
  have hh : 0 ≤ 4*A^2*s^2 - 2*A := by
    apply nonneg_of_mul_nonneg_left _ hl
    linarith only [he,mul_nonneg hA.le hL]
  have hh' : 4*A^2*s^2 - 2*A ≤ 4*A^2*d^2 - 2*A + 2*A*q :=
    (sub_le_sub (mul_le_mul_of_nonneg_left
      (sq_le_sq₀ hs.le (hs.le.trans hd) |>.mpr hd) (by positivity : 0 ≤ 4*A^2)) (le_refl (2*A))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hq.1))
  have hs' := mul_le_mul hh' hv hl.le (hh.trans hh')
  have ht' := mul_le_mul (mul_le_of_le_one_right (by positivity : 0 ≤ 2*A) hq.2)
    (le_refl L) hL (by positivity)
  have ht'' := mul_le_mul_of_nonneg_left ht (mul_nonneg (by positivity : 0 ≤ 2*A) hq.1)
  linarith only [hs',ht',ht'']

theorem BallEq.choose_test (h : BallEq R k f u) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ StrictTest k u C A R := by
  obtain ⟨l,L,hl,hlL,hb⟩ := h.uniform_ellipticity
  let ρ := Real.arctan (R/2)
  let r := Real.arctan R
  have hρ : 0 < ρ := Real.arctan_pos.mpr (half_pos h.radius)
  have hr : 0 < r := Real.arctan_pos.mpr h.radius
  obtain ⟨A,hA,he⟩ := barrier_parameter (B:=2*l+2*(n*L)) (b:=4*ρ^2*l)
    (by positivity) hC (2*r)
  refine ⟨A,hA,fun x hx hx' => ?_⟩
  have hne := norm_pos_iff.mp ((half_pos h.radius).trans_le hx)
  obtain ⟨hell,htr⟩ := hb x (mem_disk.mpr hx')
  have hu := unit_distance hne
  rw [gradientLength,gradient_norm] at hu
  have hlow : ρ ≤ distance x := Real.arctan_strictMono.monotone hx
  have hupp : distance x ≤ r := Real.arctan_strictMono.monotone hx'
  have hv := (hell _ hu).1
  have hL : 0 ≤ (n:ℝ) * L := mul_nonneg (Nat.cast_nonneg _) (hl.le.trans hlL)
  have h₀ := annulus_bound hl hL hρ hlow (distance_cot_bound hne) htr hv hA
    (le_trans (by positivity) he.le)
  have hp : 0 < exponential A x := Real.exp_pos _
  rw [test_length hne hA,distanceSq_length hne,annulus_contraction hne]
  calc
    _ ≤ exponential A x * (C * (1+A*(2*r))) := by
      unfold test
      have hh := mul_le_mul_of_nonneg_left hupp (mul_pos hA hp).le
      linarith only [mul_le_mul_of_nonneg_left hh hC,
        mul_nonneg hC (Real.exp_pos (-A*Real.arctan R ^ 2)).le]
    _ < exponential A x * (A^2*(4*ρ^2*l) - A*(2*l+2*(n*L))) := mul_lt_mul_of_pos_left he hp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      simpa only [mul_assoc] using h₀

end CapillaryCM.FRT
