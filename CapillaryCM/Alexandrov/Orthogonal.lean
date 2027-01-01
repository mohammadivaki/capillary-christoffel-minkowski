import CapillaryCM.Alexandrov.Path

/-! # The form on the orthogonal complement of a positive function
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

def QuadraticBound (R : ℝ) (A : E n → DualMat n) (d b : E n → ℝ) : Prop :=
  ∀ {u v}, Test R u → Test R v → EqOn (op A d u) (potential A d b * v) (disk n R) →
    pair R A d u u ≤ pair R A d v u

theorem Test.op_congr_on (hu : Test R u) (hv : Test R v) (hR : 0 < R)
    (he : EqOn u v (disk n R)) : EqOn (op A d u) (op A d v) (disk n R) := by
  intro x hx
  rw [op,op,disk_Hess_eq hR hu.reg hv.reg he hx,height,height,
    disk_deriv_eq hR hx (hu.reg.diff hx) (hv.reg.diff hx) he,he hx]

theorem Test.zero_of_sum (hu : Test R u) (hv : Test R v) (hb : Test R b) (hR : 0 < R)
    (hp : Positive R b) (he : EqOn (op A d u) (potential A d b * (u+v)) (disk n R))
    (ht : ∃ c : ℝ, EqOn (u+v) (c • b) (disk n R)) : EqOn (op A d v) 0 (disk n R) := by
  obtain ⟨c,hc⟩ := ht
  intro x hx
  have hh := (hu.add hv).op_congr_on (A:=A) (d:=d) (hb.smul c) hR hc hx
  have hi : potential A d b x * (c * b x) = c * op A d b x := by
    rw [potential]
    have hn := (hp x hx).ne'
    field_simp
  rw [op_add (hu.reg _ hx) (hv.reg _ hx),op_smul (hb.reg _ hx),he hx,Pi.mul_apply,hc hx,
    Pi.smul_apply,smul_eq_mul,hi] at hh
  exact add_eq_left.mp hh

theorem Elliptic.orthogonal (h : Elliptic R A d) (hn : 0 < n) (hR : 0 < R)
    (hb : C3 R b) (hr : Robin R b) (hp : Positive R b) (hQ : QuadraticBound R A d b)
    (hv : Test R v) (he : pair R A d b v = 0) :
    pair R A d v v ≤ 0 ∧ (pair R A d v v = 0 → EqOn (op A d v) 0 (disk n R)) := by
  obtain ⟨u,hu,ho⟩ := h.solve hn hR hb hr hp hv he
  have hg := hu.add hv
  have hq := hQ hu hg ho
  have ht := h.energy hR ⟨hb.c2,hr⟩ hp hg
  have hm : mass R (potential A d b) (u+v) = pair R A d (u+v) u := (pair_congr ho).symm
  have hi (w : E n → ℝ) (hw : Test R w) :
      pair R A d (u+v) w = pair R A d u w + pair R A d v w := by
    simpa using h.left hu hv hw 1
  have hg' : pair R A d (u+v) (u+v) = pair R A d u u + 2 * pair R A d v u + pair R A d v v := by
    rw [hi _ hg,h.green hu hg,h.green hv hg,hi _ hu,hi _ hv,h.green hu hv]
    ring
  rw [hi _ hu] at hq hm
  refine ⟨by linarith only [ht.1,hq,hm,hg'],fun hz => ?_⟩
  apply hu.zero_of_sum hv ⟨hb.c2,hr⟩ hR hp ho
  exact ht.2 (by linarith only [ht.1,hq,hm,hg',hz])

end CapillaryCM.Alexandrov
