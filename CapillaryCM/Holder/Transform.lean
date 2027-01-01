import CapillaryCM.Holder.Phi

/-! # The determinant and the elementary symmetric functions in the two charts
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

open CapillaryLp.Wide (unitCap zeta_bijective roundSigma)
open Round (AffineRep CapillaryFunction)
variable {θ : ℝ} {σ Φ : E (n+1) → ℝ} {C : Condition n}

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Submodule ℝ V} {T : Submodule ℝ W}
    {U : V →L[ℝ] H n (Real.tan θ) α ℝ} {D : W →L[ℝ] H n (Real.tan θ) α ℝ}
    {M : HolderModel n (Real.tan θ) α (m+2) ℝ} {N : HolderModel n (Real.tan θ) α m ℝ}
    {Z : V →ₗ[ℝ] (E n → ℝ)}

variable {F : V → W} {P : V → Prop} {G : M.Carrier → N.Carrier} {p : space S U M}

theorem operator_iff (hθ : Acute θ) (hk : k ≤ n)
    (hz : RobinSpace (Real.tan θ) α U Z) (he : Function.Injective D)
    (hf : ∀ v, ∀ x : disk n (Real.tan θ), D (F v) x = area k (Z v) x.val)
    (v : space S U M) (b : space T D N) :
    EqOn (roundSigma θ k (source Z v)) (datum k b) (unitCap n θ) ↔ F v.val.1 = b.val.1 := by
  have hh (x : disk n (Real.tan θ)) :
      roundSigma θ k (source Z v) (zeta (Real.tan θ) x.val) =
        (n.choose k : ℝ) * D (F v.val.1) x / (Hess w x.val).det := by
    rw [(source_rep Z v).sigma hθ (hz.c2 _) x.2 hk,hf]
    rfl
  constructor
  · intro h
    apply he
    apply HolderSpace.ext
    intro x
    have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
    have ha := h ((zeta_bijective n hθ).mapsTo x.2)
    rw [hh x,datum_at k b x] at ha
    exact mul_left_cancel₀ hc.ne' ((div_left_inj₀ (Hess_w_pos x.val).det_pos.ne').mp ha)
  intro h q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [hh ⟨x,hx⟩,datum_at k b ⟨x,hx⟩,h]

theorem local_phi (hθ : Acute θ)
    (hd : CapSpace θ (B₁ θ m α C) (source (S:=S) (U:=U) (M:=M) Z))
    (ht : CapSpace θ (B₂ θ m α C) (datum (T:=T) (D:=D) (N:=N) k))
    (hop : ∀ v : space S U M, ∀ b : space T D N,
      EqOn (roundSigma θ k (source Z v)) (datum k b) (unitCap n θ) ↔ F v.val.1 = b.val.1)
    (hpos : ∀ v : space S U M, P v.val.1 → Definite θ (source Z v))
    (hi : FullDisk.InverseNear (space S U M) (space T D N)
      (Prod.map F G) (fun v => P v.1) p) :
    LocalPhi θ k m α C (source (S:=S) (U:=U) (M:=M) Z)
      (datum (T:=T) (D:=D) (N:=N) k) p := by
  obtain ⟨J,H,L,hj,hp,hJ,hH,hr,hl⟩ := hi
  have hj' (v) : EqOn (roundSigma θ k (source Z v)) (datum k (J v)) (unitCap n θ) :=
    (hop v (J v)).mpr (congrArg Prod.fst (hj v)).symm
  have hL := phi_derivative hd (fun _ hq => data_eval k hθ hq) hj' hJ
  refine ⟨hd,ht,hpos p hp,J,H,L,hj',hL,hJ,hH,?_,hl⟩
  exact hr.mono fun f h => ⟨hpos _ h.1,h.2⟩

end CapillaryCM.Holder
