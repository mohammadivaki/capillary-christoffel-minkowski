import CapillaryCM.Minkowski.Coefficients

/-! # The uniform boundary Hölder estimate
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

variable {T : ℕ → ℝ} {β : ℝ} {i : ℕ}

open Matrix CapillaryLp.TraceEstimate

variable {H P Q : Mat n} {F : E n → ℝ}


open DiskSpace

open CapillaryLp.EK
variable {J L : ℝ≥0} {p : ℕ → ℝ} {S : Set (Mat n)}

theorem UnitFamily.equation (h : UnitFamily p U V β D M) :
    ∃ (S : Set (Mat n)) (J : ℝ≥0), IsCompact S ∧ ∀ i,
      Nonempty (Frame 1 n β J S {1} (kelvin 1 (V i))) := by
  obtain ⟨S,hS,hb⟩ := h.compact_range
  obtain ⟨K,hK⟩ := h.lead_uniform.holder
  obtain ⟨L,A,hL⟩ := h.offset_uniform
  obtain ⟨B,hB⟩ := h.level_uniform
  obtain ⟨J,hk,hl,ha,hb',_⟩ := EK.common_constant K L A B 0
  refine ⟨S,J,hS,fun i => ⟨⟨reflectedShape (p i) (V i),fun _ => 1,leading (p i),zeroth (p i) (V i),
    (of_c2 (h.regular i) (h.robin i)).kelvin_cd zero_lt_one,hb i,fun x _ => h.pd i x,
    fun _ _ => rfl,?_,fun x _ => leading_mem (h.pos.trans_le (h.left i)) (h.right i) x,
    fun _ hx => ((hL i).2 _ hx).trans (NNReal.coe_le_coe.mpr ha),
    fun _ _ => reflected_formula (h.pos.trans_le (h.left i)) (h.regular i) (h.robin i) _,
    LipschitzOnWith.of_dist_le_mul (fun _ _ _ _ => by simp; positivity),
    holderOnWith_one.mp ((hK i).mono_const hk),holderOnWith_one.mp ((hL i).1.mono_const hl),
    (hB i).weaken hb'⟩⟩⟩
  intro x _
  rw [h.md]
  have hh := h.lower i _ (EK.foot_mem zero_lt_one x)
  exact hh.trans (le_mul_of_one_le_left (h.pos.le.trans hh)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))

theorem UnitFamily.holder (h : UnitFamily p U V β D M) :
    ∃ (α B : ℝ≥0), 0 < α ∧ α < 1 ∧ ∀ i, HolderOnWith B α (D2 (V i)) (disk n 1) := by
  obtain ⟨S,J,hS,hf⟩ := h.equation
  have hp : ∀ P ∈ ({1} : Set (Mat n)), P.PosDef := by
    rintro P (rfl : P = 1)
    exact Matrix.PosDef.one
  obtain ⟨α,B,hα,ha,he⟩ := frame_estimate_top zero_lt_one h.dim le_rfl h.pos J hS
    isCompact_singleton hp
  obtain ⟨_,hc⟩ := (correction_uniform zero_lt_one h.regular h.robin h.jet).holder
  refine ⟨α,B,hα,ha,fun i => ?_⟩
  obtain ⟨F⟩ := hf i
  have hd : C3 1 (V i) := fun _ hx => (h.smooth i _ hx).of_le (by simp)
  have he' := he _ F (kelvin_holds zero_lt_one hd (h.robin i) hα ha.le
    (holderOnWith_one.mp (hc i)))
  exact he'.congr (EK.D2_eq zero_lt_one (fun _ _ => F.reg.contDiffAt) (h.regular i) kelvin_in)

end CapillaryCM.Minkowski
