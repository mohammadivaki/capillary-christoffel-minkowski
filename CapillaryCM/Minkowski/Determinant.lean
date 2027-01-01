import CapillaryLp.MixedTangent
import CapillaryLp.TraceMetric
import CapillaryCM.Green.Identity

/-! # Rigidity of the mixed determinants of two positive matrices
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal Matrix.Norms.Elementwise

namespace CapillaryCM.Minkowski

open CapillaryLp CapillaryLp.Wide

variable {n : ℕ} {R θ : ℝ} {Γ Λ : Set (E (n+1))} {K : Solid (n+1)}
    {ν : E (n+1) → E (n+1)} {Φ σ : E (n+1) → ℝ} {u v : E n → ℝ}
    {x y : E n} {Y Z : E n → E (n+1)} {F G : E n → E n}
    {q d e₀ a b z : E (n+1)} {r t : ℝ} {α : ℝ≥0}


open Matrix CapillaryLp.TraceEstimate CapillaryCM.Round

variable {P Q H : Mat n}

theorem trace_formula (hn : 0 < n) (hp : P.PosDef) (hh : H.PosSemidef) :
    tr P H = (P⁻¹ * H).trace := by
  obtain ⟨v,hv⟩ := psd_rank_sum hh
  rw [hv,map_sum,Finset.mul_sum,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_vecMulVec,trace_vecMulVec]
  change tr P (CapillaryLp.outer (WithLp.toLp 2 (v i)) (WithLp.toLp 2 (v i))) = _
  rw [tr_outer hn hp,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rfl

theorem trace_difference (hn : 0 < n) (hp : P.PosDef) (hq : Q.PosDef)
    (he : tr P Q = n) (he' : tr Q P = n) : P = Q := by
  let D := Q - P
  have hd : D.IsHermitian := hq.isHermitian.sub hp.isHermitian
  have hh : (D * Q⁻¹ * D).PosSemidef := by
    simpa only [hd.eq] using hq.inv.posSemidef.conjTranspose_mul_mul_same D
  have h₁ := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
  have h₂ := Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hq.det_pos.ne')
  have h₃ := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hq.det_pos.ne')
  have hid : P⁻¹ * (D * Q⁻¹ * D) = (P⁻¹ * Q - 1) - (1 - Q⁻¹ * P) := by
    rw [show D = Q-P from rfl,← mul_assoc,← mul_assoc,mul_sub P⁻¹,h₁,sub_mul,one_mul,
      mul_assoc,h₃,mul_one,sub_mul,mul_sub,mul_sub,h₁,h₂]
  have hz : tr P (D * Q⁻¹ * D) = 0 := by
    rw [trace_formula hn hp hh,hid,trace_sub,trace_sub,trace_sub,← trace_formula hn hp hq.posSemidef,
      ← trace_formula hn hq hp.posSemidef,he,he',trace_one,Fintype.card_fin,sub_self]
  have hD : D = 0 := by
    apply Matrix.mulVec_injective
    funext a
    rw [zero_mulVec]
    by_contra ht
    have hu := form_le_tr hn hp hh (WithLp.toLp 2 a)
    rw [hz,zero_mul] at hu
    change a ⬝ᵥ (D * Q⁻¹ * D) *ᵥ a ≤ 0 at hu
    have heq : a ᵥ* D = D *ᵥ a := by
      simpa only [star_trivial,hd.eq] using vecMul_conjTranspose D a
    rw [mul_assoc,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec a,heq] at hu
    exact (hq.inv.dotProduct_mulVec_pos ht).not_ge (by simpa only [star_trivial] using hu)
  exact (sub_eq_zero.mp hD).symm

theorem slot_trace_self (hn : 0 < n) (hp : P.PosDef) (he : slot n P 1 Q = P.det) :
    tr P Q = n := by
  have hc : copies n n P 1 = copies n 1 P P := by
    funext i
    simp [copies,i.isLt]
  rw [slot_apply hn,hc,← slot_apply hn] at he
  change ((n:ℝ) / P.det) * slot 1 P P Q = _
  rw [he,div_mul_cancel₀ _ hp.det_pos.ne']

theorem slot_lower (hn : 0 < n) (hp : P.PosDef) (hq : Q.PosDef) (he : P.det = Q.det) :
    P.det ≤ slot n P 1 Q := by
  have hm : md n P 1 = md n Q 1 := by rw [md_top,md_top,he]
  simpa only [md_top] using md_tangent hn le_rfl hp hq PosDef.one hm

end CapillaryCM.Minkowski
