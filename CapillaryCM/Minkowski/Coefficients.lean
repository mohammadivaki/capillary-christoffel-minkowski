import CapillaryCM.Minkowski.Frames

/-! # Uniform control of the reflected coefficients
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

namespace UnitFamily

variable (h : UnitFamily p U V β D M)

include h

theorem regular (i : ℕ) : C2 1 (V i) := (h.smooth i).reg

theorem twice : Uniform 1 (fun i (x : E n) => 2 * coefficient (p i) x) (disk n 1) := by
  have ha := h.pos
  have hi : Uniform 1 (fun i (_ : E n) => 1/(p i)^2) (disk n 1) := by
    refine ⟨0,(1/β^2).toNNReal,fun i => ⟨holderOnWith_one.mpr
      (LipschitzOnWith.of_dist_le_mul (fun _ _ _ _ => by simp)),fun _ _ => ?_⟩⟩
    have hl := h.left i
    rw [Real.norm_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le (sq_pos_of_pos ha)
      (pow_le_pow_left₀ ha.le hl 2)).trans (Real.le_coe_toNNReal _)
  have hj : Uniform 1 (fun _ : ℕ => fun x : E n => ‖x‖^2) (disk n 1) :=
    Frozen.fixed_uniform (fun _ _ => (contDiff_id.norm_sq ℝ).contDiffAt)
  refine (hi.add hj).congr fun i x _ => ?_
  rw [coefficient_formula (ha.trans_le (h.left i))]
  ring

theorem lead_uniform :
    Uniform 1 (fun i => leading (p i) (n:=n)) (disk n (2*1)) := by
  obtain ⟨_,hs⟩ := EK.shrink_lip n zero_lt_one
  obtain ⟨_,hf⟩ := EK.foot_lip n zero_lt_one
  have hc := Frozen.inv_uniform h.twice zero_lt_one (fun i _ hx => by
    have h₀ := (coefficient_bounds h.pos (h.left i) (h.right i) hx).1
    linarith)
  exact ((lip_holds le_rfl hs).uniform zero_lt_one (disk_compact n _)).mul
    (hc.pre hf (fun _ _ => EK.foot_mem zero_lt_one _))

theorem offset_uniform :
    Uniform 1 (fun i => zeroth (p i) (V i)) (disk n (2*1)) := by
  obtain ⟨_,hf⟩ := EK.foot_lip n zero_lt_one
  have hh := uniform_height zero_lt_one le_rfl h.regular h.jet
  have h₂ := hh.post (F:=fun a => (2:ℝ) * a) (contDiff_const.mul contDiff_id)
  exact (correction_uniform zero_lt_one h.regular h.robin h.jet).sub
    (h.lead_uniform.mul (h₂.pre hf (fun _ _ => EK.foot_mem zero_lt_one _)))

theorem compact_range :
    ∃ S : Set (Mat n), IsCompact S ∧ ∀ i, ∀ x ∈ disk n (2*1), reflectedShape (p i) (V i) x ∈ S := by
  obtain ⟨A,hA,h₁⟩ := h.twice.image_compact
  obtain ⟨B,hB,h₂⟩ := (uniform_height zero_lt_one le_rfl h.regular h.jet).image_compact
  let F (z : ℝ × ℝ × Mat n) := z.1 • z.2.2 + (2 * z.2.1) • (1:Mat n)
  have hc : Continuous F := by unfold F; fun_prop
  refine ⟨_,conjugates_compact zero_lt_one
    ((hA.prod (hB.prod (hessSet_compact n M))).image hc),fun i x hx =>
      reflect_mem zero_lt_one ?_ hx⟩
  intro y hy
  refine ⟨(_,_,Hess (V i) y),⟨h₁ i hy,h₂ i hy,D2 (V i) y,
    mem_closedBall_zero_iff.mpr ((h.jet i).second _ hy),matOf_Hess _ _⟩,?_⟩
  simp only [F,shape,height,smul_add,smul_smul]

theorem level_uniform : ∃ J : ℝ≥0, ∀ i,
    LipschitzOnWith J (fun x => CapillaryLp.md n (reflectedShape (p i) (V i) x) 1)
      (disk n (2*1)) := by
  obtain ⟨L,hf⟩ := EK.foot_lip n zero_lt_one
  refine ⟨2^n * (D*L),fun i => LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have he := ((h.lip i).comp hf (fun _ _ => EK.foot_mem zero_lt_one _)).dist_le_mul x hx y hy
  simp only [Function.comp_apply] at he
  rw [h.md,h.md,dist_eq_norm,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity),
    ← dist_eq_norm,NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end UnitFamily

end CapillaryCM.Minkowski
