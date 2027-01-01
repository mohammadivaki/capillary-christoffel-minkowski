import CapillaryCM.Alexandrov.Orthogonal

/-! # A change of the positive direction in the mixed form
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

theorem Elliptic.square (h : Elliptic R A d) (hu : Test R u) (hv : Test R v) (a : ℝ) :
    pair R A d (v + a • u) (v + a • u) =
      pair R A d v v + 2 * a * pair R A d v u + a^2 * pair R A d u u := by
  rw [h.left hv hu (hv.add (hu.smul a)),h.right hv hu hv,h.right hv hu hu,h.green hu hv]
  ring

theorem Elliptic.project (h : Elliptic R A d) (hu : Test R u) (hv : Test R v) (hb : Test R b)
    (hp : 0 < pair R A d b u) :
    ∃ a : ℝ, pair R A d b (v + a • u) = 0 := by
  refine ⟨-(pair R A d b v / pair R A d b u),?_⟩
  rw [h.right hv hu hb,neg_mul,div_mul_cancel₀ _ hp.ne',add_neg_cancel]

def OnePositiveDirection (R : ℝ) (A : E n → DualMat n) (d u : E n → ℝ) :=
  ∀ {v}, Test R v → ∃ a : ℝ,
    pair R A d (v + a • u) (v + a • u) ≤ 0 ∧
    (pair R A d (v + a • u) (v + a • u) = 0 → EqOn (op A d (v + a • u)) 0 (disk n R))

theorem Elliptic.one_direction (h : Elliptic R A d) (hn : 0 < n) (hR : 0 < R)
    (hb : C3 R b) (hr : Robin R b) (hp : Positive R b) (hQ : QuadraticBound R A d b)
    (hu : Test R u) (ht : 0 < pair R A d b u) : OnePositiveDirection R A d u := by
  intro v hv
  obtain ⟨a,ha⟩ := h.project hu hv ⟨hb.c2,hr⟩ ht
  exact ⟨a,h.orthogonal hn hR hb hr hp hQ (hv.add (hu.smul a)) ha⟩

theorem Elliptic.index (h : Elliptic R A d) (hu : Test R u) (hs : 0 < pair R A d u u)
    (ht : OnePositiveDirection R A d u) (hv : Test R v) (he : pair R A d u v = 0) :
    pair R A d v v ≤ 0 ∧ (pair R A d v v = 0 → EqOn (op A d v) 0 (disk n R)) := by
  obtain ⟨a,hl,heq⟩ := ht hv
  rw [h.square hu hv,h.green hv hu,he,mul_zero,add_zero] at hl
  have hh := mul_nonneg (sq_nonneg a) hs.le
  refine ⟨by linarith only [hl,hh],fun hz => ?_⟩
  have hh' : a^2 * pair R A d u u = 0 := by linarith only [hl,hh,hz]
  have h0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hh').resolve_right hs.ne')
  simpa only [h0,zero_smul,add_zero] using heq (by simpa only [h0,zero_smul,add_zero] using hz)

theorem Elliptic.inequality (h : Elliptic R A d) (hu : Test R u) (hs : 0 < pair R A d u u)
    (ht : OnePositiveDirection R A d u) (hv : Test R v) :
    pair R A d u u * pair R A d v v ≤ pair R A d v u ^ 2 ∧
    (pair R A d u u * pair R A d v v = pair R A d v u ^ 2 ↔
      ∃ a : ℝ, EqOn (op A d (v + a • u)) 0 (disk n R)) := by
  obtain ⟨a,ha⟩ := h.project hu hv hu hs
  obtain ⟨hl,heq⟩ := h.index hu hs ht (hv.add (hu.smul a)) ha
  rw [h.right hv hu hu,h.green hu hv] at ha
  have hi : pair R A d v u = -(a * pair R A d u u) := eq_neg_of_add_eq_zero_left ha
  have hx : pair R A d u u * pair R A d v v - pair R A d v u ^ 2 =
      pair R A d u u * pair R A d (v + a • u) (v + a • u) := by
    rw [h.square hu hv,hi]
    ring
  refine ⟨sub_nonpos.mp (hx.trans_le (mul_nonpos_of_nonneg_of_nonpos hs.le hl)),
    fun h1 => ⟨a,heq ?_⟩,?_⟩
  · rw [h1,sub_self] at hx
    exact (mul_eq_zero.mp hx.symm).resolve_left hs.ne'
  rintro ⟨c,hc⟩
  have h₁ := pair_zero hc u
  have h₂ := pair_zero hc v
  rw [h.right hv hu hu,h.green hu hv] at h₁
  rw [h.right hv hu hv] at h₂
  rw [eq_neg_of_add_eq_zero_left h₂,eq_neg_of_add_eq_zero_left h₁]
  ring

end CapillaryCM.Alexandrov
