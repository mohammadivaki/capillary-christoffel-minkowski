import CapillaryCM.Alexandrov.Reference
import CapillaryCM.Alexandrov.MatrixBound

/-! # The integral bound and the kernel of the raised tensor
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

theorem Reference.compare (h : Reference R k m g b) (hp : Definite R g)
    (hu : Test R u) (hx : x ∈ disk n R)
    (he : Qop k g u x = potential (principal k g) (lower k g) b x * t) :
    quadratic m g b u x ≤ t * Qop k g u x ∧
    (quadratic m g b u x = t * Qop k g u x → t = 0 → tensorMat u x = 0) := by
  have hn := h.start.trans_lt h.stop
  have hb := hp.op_pos h.definite (by omega) k x hx
  have hd := h.positive x hx
  have hs := pow_pos (scale_pos x) (n+1)
  have heq (v : E n → ℝ) : Qop k g v x =
      scale x ^ (n+1) * two m (tensorMat g x) (tensorMat v x) (tensorMat b x) := by
    rw [op_eq,h.eq _ hx]
  rw [heq] at hb
  have hg := pos_of_mul_pos_right hb hs.le
  change Qop k g u x = Qop k g b x / b x * t at he
  rw [heq,heq] at he
  have hr : b x * two m (tensorMat g x) (tensorMat u x) (tensorMat b x) =
      t * two m (tensorMat g x) (tensorMat b x) (tensorMat b x) := by
    rw [div_mul_eq_mul_div,eq_div_iff hd.ne'] at he
    apply mul_left_cancel₀ hs.ne'
    linarith only [he]
  obtain ⟨hl,hh⟩ := matrix_comparison (by omega) (hp _ hx) (h.definite _ hx)
    (tensorMat_symm (hu.reg _ hx)) m hd hg hr
  rw [heq,quadratic,mul_assoc,mul_left_comm t]
  exact ⟨mul_le_mul_of_nonneg_left hl hs.le,fun h1 => hh (mul_left_cancel₀ hs.ne' h1)⟩

theorem Reference.bound (h : Reference R k m g b) (hR : 0 < R)
    (hg : Test R g) (hp : Definite R g) : QuadraticBound R (principal k g) (lower k g) b := by
  intro u v hu hv he
  have hn := h.start.trans_lt h.stop
  change Qform R k g u u ≤ Qform R k g v u
  rw [← h.identity hR hg hu]
  have hc : ContinuousOn (fun x => v x * Qop k g u x) (disk n R) :=
    hv.reg.cont.mul (hg.op_cont hu (by omega) _)
  exact (ordered_integrals hR (h.cont hg hu) hc
    (fun x hx => (h.compare hp hu hx (he hx)).1)).1

theorem Reference.null (h : Reference R k m g b) (hR : 0 < R)
    (hg : Test R g) (hp : Definite R g) (hu : Test R u) (he : EqOn (Qop k g u) 0 (disk n R)) :
    EqOn (tensorMat u) 0 (disk n R) := by
  have hc (x : E n) (hx : x ∈ disk n R) :
      quadratic m g b u x ≤ 0 ∧ (quadratic m g b u x = 0 → tensorMat u x = 0) := by
    have hl := h.compare hp hu hx (t:=0) (by rw [mul_zero]; exact he hx)
    rw [zero_mul] at hl
    exact ⟨hl.1,fun hz => hl.2 hz rfl⟩
  have hz : EqOn (quadratic m g b u) 0 (disk n R) := by
    apply (ordered_integrals hR (h.cont hg hu) continuousOn_const (fun x hx => (hc x hx).1)).2
    rw [h.identity hR hg hu,Qform,pair_zero he]
    simp
  exact fun x hx => (hc x hx).2 (hz hx)

end CapillaryCM.Alexandrov
