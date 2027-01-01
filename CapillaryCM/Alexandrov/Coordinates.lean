import CapillaryCM.Alexandrov.Direction
import CapillaryCM.Round.LocalAF

/-! # The two spherical arguments of the mixed integral
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

variable {θ : ℝ} {Γ : Set (E (n+1))} {K : Solid (n+1)} {ν : E (n+1) → E (n+1)}
    {Φ σ : E (n+1) → ℝ} {q : E (n+1)} {z : E n}

theorem scale_slot (hn : 0 < n) (k : ℕ) (H D : Mat n) (t : ℝ) :
    slot k (t • H) (t • 1) (t • D) = t^n * newton k H D := by
  rw [newton,slot_apply hn,slot_apply hn,← discriminant_scale]
  refine congrArg mixedDiscriminant (funext fun i => ?_)
  rw [Function.update_apply,Function.update_apply]
  split
  · rfl
  rw [copies,copies]
  split <;> rfl

theorem chart_Qk (hθ : Angle θ) (hn : 0 < n) (k : ℕ)
    (he : Represents θ σ g) (hf : Represents θ Φ v)
    (hg : Test (radius θ) g) (hv : Test (radius θ) v) (hx : x ∈ disk n (radius θ)) :
    Qk θ k σ Φ (modelPoint θ x) = newton k (tensorMat g x) (tensorMat v x) := by
  rw [Qk,he.matrix hθ hg.reg hx,hf.matrix hθ hv.reg hx,metricMatrix,roundIndex,translate_model,
    project_stereo,matrix_eq,scale_slot hn,det_smul,det_one,Fintype.card_fin,mul_one,
    mul_div_cancel_left₀ _ (pow_pos (pow_pos (scale_pos x) _) _).ne']

theorem chart_pair {Ψ : E (n+1) → ℝ} (hθ : Angle θ) (hn : 0 < n) (k : ℕ)
    (he : Represents θ σ g) (hf : Represents θ Φ v) (hl : Represents θ Ψ u)
    (hg : Test (radius θ) g) (hv : Test (radius θ) v) :
    Qpair θ k σ Ψ Φ = Qform (radius θ) k g u v := by
  rw [Qpair,cap_integral hθ]
  change _ = ∫ x in disk n (radius θ), u x * Qop k g v x
  refine setIntegral_congr_fun (disk_compact n _).measurableSet fun x hx => ?_
  rw [hl.eq hx,chart_Qk hθ hn k he hf hg hv hx,op_eq,pow_succ]
  ring

theorem chart_equality (hθ : Angle θ) (he : Represents θ σ g) (hf : Represents θ Φ v) :
    (∃ (a : ℝ) (z : E n), EqOn (v + a • g) (innerSL ℝ z) (disk n (radius θ))) ↔
      ∃ (a : ℝ) (p : E (n+1)), p ∈ ground n ∧
        ∀ q ∈ unitCap n θ, Φ q = a * σ q + ⟪p,q⟫ := by
  constructor
  · rintro ⟨a,z,hz⟩
    refine ⟨-a,horizontal z,?_,?_⟩
    · change ⟪ambient n (z,0),vertical n⟫ = 0
      rw [vertical_component]
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
    rw [real_inner_comm,horizontal_inner,he.eq hx,hf.eq hx]
    have hh : v x + a * g x = ⟪z,x⟫ := hz hx
    rw [← hh]
    ring
  rintro ⟨a,p,hp,h⟩
  obtain ⟨⟨z,t⟩,rfl⟩ := (ambient n).surjective p
  have ht : t = 0 := (vertical_component (z,t)).symm.trans hp
  subst t
  refine ⟨-a,z,fun x hx => ?_⟩
  have hh := h _ ((model_bijective n hθ).mapsTo hx)
  change Φ (modelPoint θ x) = a * σ (modelPoint θ x) + ⟪horizontal z,modelPoint θ x⟫ at hh
  rw [real_inner_comm,horizontal_inner,he.eq hx,hf.eq hx] at hh
  change v x + -a * g x = ⟪z,x⟫
  apply mul_left_cancel₀ (scale_pos x).ne'
  linarith only [hh]

end CapillaryCM.Alexandrov
