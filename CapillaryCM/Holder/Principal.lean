import CapillaryCM.Holder.Linear
import CapillaryCM.Full.Ellipticity

/-! # Schauder regularity of the first variation
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

open Matrix

def symbol (k : ℕ) (u w₀ : E n → ℝ) (x : E n) : DualMat n :=
  fderiv ℝ (fun G => md k G (Hess w₀ x)) (Hess u x)

theorem symbol_apply (hkn : k ≤ n) (u w₀ : E n → ℝ) (x : E n) (G : Mat n) :
    symbol k u w₀ x G = k * slot k (Hess u x) (Hess w₀ x) G :=
  D_md_left hkn _ _ _

theorem symbol_smooth (n k : ℕ) : ContDiff ℝ ∞
    (fun p : Mat n × Mat n => fderiv ℝ (fun G => md k G p.2) p.1) := by
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  let G (p : Mat n × Mat n) (M : Mat n) := md k M p.2
  have he : ContDiffAt ℝ ∞ (Function.uncurry G) (p,p.1) :=
    md_cd contDiffAt_snd contDiffAt_fst.snd k
  exact he.fderiv (g:=Prod.fst) contDiffAt_fst (by simp)

theorem regular_Hess (hR : 0 < R) (hu : C2 R u) (hf : Regular R α (m+2) u) :
    Regular R α m (Hess u) :=
  ((hf.hess hR hu).linear (matOf n)).congr (fun _ _ => matOf_Hess u _)

theorem symbol_regular (hr : RangeCondition R α)
    (hu : C2 R u) (hw : C2 R w₀) (hf : Regular R α (m+2) u)
    (hg : Regular R α (m+2) w₀) (k : ℕ) : Regular R α m (symbol k u w₀) :=
  ((regular_Hess hr.pos hu hf).prod (regular_Hess hr.pos hw hg)).map hr.low
    (symbol_smooth n k)

theorem symbol_principal (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hw : Cap R w₀) (hf : Regular R α (m+2) u)
    (hg : Regular R α (m+2) w₀) : PrincipalPart R α (symbol k u w₀) := by
  refine ⟨(symbol_regular hr hu.reg hw.reg hf hg k).holds,?_,?_⟩
  · intro x hx b hb
    rw [symbol_apply hkn]
    exact mul_pos (by positivity) (FullDisk.slot_pos hk hkn (hu.Hess_posDef hx).posSemidef
      (hw.Hess_posDef hx) (md_pos (hu.Hess_posDef hx) (hw.Hess_posDef hx) k) hb)
  intro x hx M
  have hn := outer_ne hr.pos (show x ∈ DiskSpace.outer n R from hx.ge)
  have he := slot_mirror hn k (Hess u x) (Hess w₀ x) M
  rw [Hess_mirror hr.pos hu.reg hu.robin hx,Hess_mirror hr.pos hw.reg hw.robin hx] at he
  rw [symbol_apply hkn,symbol_apply hkn,he]

theorem variation_regular (hr : RangeCondition R α) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hw : Cap R w₀) (hf : Regular R α (m+2) u)
    (hg : Regular R α (m+2) w₀) (hv : C2 R v) (hb : Robin R v)
    (h₂ : Regular R α 2 v) (h : Regular R α m f)
    (he : ∀ x ∈ disk n R, f x = (k:ℝ) * mixedVariation k u w₀ v x) :
    Regular R α (m+2) v := by
  refine linear_regular hr (hk.trans hkn) (symbol_principal hr hk hkn hu hw hf hg)
    (symbol_regular hr hu.reg hw.reg hf hg k) hv hb h₂ (h.congr ?_)
  intro x hx
  rw [he _ hx,linearOp,symbol_apply hkn]
  rfl

end CapillaryCM.Holder
