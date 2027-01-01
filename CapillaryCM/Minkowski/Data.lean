import CapillaryCM.Minkowski.Uniform

/-! # Smooth data with vanishing horizontal moments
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

def recover (q : (ℝ × E n) × (E n × ℝ)) :=
  (scale (q.1.1 • q.2.1) ^ (n+1))⁻¹ * (q.2.2 - ⟪q.1.2,q.2.1⟫)

def removeWeight (r : ℝ) (g : E n → ℝ) (x : E n) :=
  (scale (r • x) ^ (n+1))⁻¹ * g x

def smoothData (r : ℝ) (g : E n → ℝ) := removeWeight r (corrected g)

theorem recover_reg (n : ℕ) : ContDiff ℝ ∞ (recover (n:=n)) := by
  have hc : ContDiff ℝ ∞ (fun q : (ℝ × E n) × (E n × ℝ) => q.1.1 • q.2.1) := by
    fun_prop
  have hh := (((scale_smooth n).comp hc).pow (n+1)).inv
    (fun p => pow_ne_zero _ (scale_pos _).ne')
  exact hh.mul (contDiff_snd.snd.sub (contDiff_fst.snd.inner ℝ contDiff_snd.fst))

theorem remove_reg (r : ℝ) {m : WithTop ℕ∞} (hm : m ≤ ∞) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (removeWeight r g) := by
  have hc : ContDiff ℝ ∞ (fun x : E n => r • x) := by fun_prop
  have hh := (((scale_smooth n).comp hc).pow (n+1)).inv
    (fun p => pow_ne_zero _ (scale_pos _).ne')
  exact (hh.of_le hm).mul hg

theorem smooth_reg (r : ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (smoothData r g) :=
  remove_reg r le_rfl (corrected_smooth hg)

theorem smooth_balanced (r : ℝ) (hg : Continuous g) :
    ZeroMoment (fun x => scale (r • x) ^ (n+1) * smoothData r g x) := by
  have he : (fun x => scale (r • x) ^ (n+1) * smoothData r g x) = corrected g :=
    funext fun _ => mul_inv_cancel_left₀ (pow_ne_zero _ (scale_pos _).ne') _
  rw [he]
  exact corrected_zero hg

theorem smooth_limit {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 r))
    (hg : ContDiff ℝ 2 g) (ha : ApproxJets 1 g U) (hz : ZeroMoment g) :
    ToOrderTwo (fun i => smoothData (s i) (U i)) (removeWeight r g) := by
  intro p hp Z hZ x hx ht
  have h₀ := AtPoint.const (Z:=Z) (x:=x) ((hs.prodMk_nhds (offset_limit hg ha hz)).comp hp)
  have h₁ := (AtPoint.id ht).prod (toOrderTwo_of_approx hg ha hp hZ hx ht)
  have hc : ContDiff ℝ 2 (recover (n:=n)) := (recover_reg n).of_le (by simp)
  have hlim := (h₀.prod h₁).comp (l:=recover) (fun _ => hc.contDiffAt) hc.contDiffAt
  have he : (fun y : E n => recover ((r,0),(y,g y))) = removeWeight r g :=
    funext fun y => by simp [recover,removeWeight]
  rw [← he]
  exact hlim

theorem remove_data (h : EqOn g (density θ Φ) (disk n 1)) :
    EqOn (removeWeight (radius θ) g) (data θ Φ) (disk n 1) := by
  intro x hx
  rw [removeWeight,h hx,density,inv_mul_cancel_left₀ (pow_ne_zero _ (scale_pos _).ne')]

end CapillaryCM.Minkowski
