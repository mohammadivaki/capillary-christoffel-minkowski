import CapillaryLp.FullRank

/-! # The equation in a projective chart
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

/-- The equation in a projective chart on a closed geodesic ball.
The support may change sign. No boundary condition is imposed on the ball. -/
structure BallEq (R : ℝ) (k : ℕ) (f u : E n → ℝ) : Prop where
  radius : 0 < R
  degree : 1 ≤ k
  dim : k < n
  reg : C3 R u
  rhs : C2 R f
  nn : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 u x b b
  level : ∀ x ∈ disk n R, 0 < scaledSigma k x (Hess u x)
  eqn : ∀ x ∈ disk n R, recipSigma k x (Hess u x) = f x
  convex : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 f x b b

namespace BallEq

theorem psd (h : BallEq R k f u) (hx : x ∈ disk n R) :
    (Hess u x).PosSemidef := by
  have hc := h.reg.c2 _ hx
  refine psd_form (isHermitian_hessianMatrix hc) fun b => ?_
  rw [form_Hess hc]
  exact h.nn _ hx b

theorem elliptic (h : BallEq R k f u) (hx : x ∈ disk n R)
    (ha : a ≠ 0) : 0 < lin k x (Hess u x) (outer a a) :=
  lin_strict h.degree h.dim (h.psd hx) (h.level _ hx) ha


theorem around (hx : ‖x‖ < R) : ∀ᶠ y in 𝓝 x, ‖y‖ < R :=
  continuousAt_id.norm.eventually_lt continuousAt_const hx

theorem eq_near (h : BallEq R k f u) (hx : ‖x‖ < R) :
    f =ᶠ[𝓝 x] composed k u :=
  (around hx).mono fun _ hy => (h.eqn _ (mem_disk.mpr hy.le)).symm

end BallEq

end CapillaryCM.FRT
