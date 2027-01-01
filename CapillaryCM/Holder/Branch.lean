import CapillaryCM.Holder.Family
import CapillaryCM.Holder.Phi

/-! # Openness for a continuous family of right-hand sides
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Holder

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {a b : E n} {A : E n → DualMat n}

variable {V W X Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Submodule ℝ V} {T : Submodule ℝ W}
    {U : V →L[ℝ] H n R α ℝ} {D : W →L[ℝ] H n R α ℝ}
    {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}

variable {F : V → W} {L : V →L[ℝ] W} {P : V → Prop} {Z : V → E n → ℝ}
    {z : space S U M}

open HolderModel

variable [FiniteDimensional ℝ X] {K : Set X} {t : X} {g : X → E n → ℝ} {Y₀ : X → W}
    {θ : ℝ} {C : Condition n}
    {ρ : space S U M → E (n+1) → ℝ}
    {δ : space T D (build n R α m ℝ) → E (n+1) → ℝ}

theorem branch (hr : RangeCondition R α)
    (hi : LocalPhi θ k m α C ρ δ z)
    (hop : ∀ v b, EqOn (Wide.roundSigma θ k (ρ v)) (δ b) (Wide.unitCap n θ) ↔
      F v.val.1 = b.val.1)
    (hp : ∀ v, Definite θ (ρ v) → P v.val.1)
    (h : ∀ t ∈ K, ∀ x ∈ disk n R, SmoothNear (Function.uncurry g) (t,x))
    (hc : ContinuousOn Y₀ K) (hm : ∀ t ∈ K, Y₀ t ∈ T)
    (he : ∀ t ∈ K, ∀ p : disk n R, D (Y₀ t) p = g t p) (ht : t ∈ K)
    (h₀ : Y₀ t = F z.val.1) :
    ∀ᶠ s in 𝓝 t, s ∈ K → ∃ v ∈ S, P v ∧ F v = Y₀ s ∧ Regular R α (m+2) (raw (U v)) := by
  obtain ⟨H,hH,hh⟩ := family hr.high.le h m
  have ha (s : X) (hs : s ∈ K) : (Y₀ s,H s) ∈ space T D (build n R α m ℝ) := by
    refine ⟨hm s hs,HolderSpace.ext fun p => ?_⟩
    exact (he s hs p).trans ((hh s hs p.2).symm.trans (raw_coe _ _))
  let b : space T D (build n R α m ℝ) := ⟨(Y₀ t,H t),ha t ht⟩
  have hb := hi.range ((hop z b).mpr h₀.symm)
  rw [nhds_subtype _ _,eventually_comap] at hb
  have hlim := (hc.prodMk hH).continuousWithinAt ht |>.tendsto
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [hlim.eventually hb,self_mem_nhdsWithin] with s h' hs
  obtain ⟨p,hp',heq⟩ := h' ⟨(Y₀ s,H s),ha s hs⟩ rfl
  exact ⟨p.val.1,p.property.1,hp p hp',(hop _ _).mp heq,regular p.property⟩

end CapillaryCM.Holder
