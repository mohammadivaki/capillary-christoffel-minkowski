import CapillaryCM.Holder.Map
import CapillaryCM.Full.SubspaceIFT

/-! # The two closed subspaces at a fixed order

The two coordinates represent the same function. The first carries the
Robin, moment or symmetry conditions. The second carries the Hölder norm
of order m + 2 in the domain and order m in the target.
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

def space (S : Submodule ℝ V) (U : V →L[ℝ] H n R α ℝ)
    (N : HolderModel n R α m ℝ) : Submodule ℝ (V × N.Carrier) where
  carrier := {p | p.1 ∈ S ∧ U p.1 = N.store p.2}
  zero_mem' := ⟨S.zero_mem,by simp⟩
  add_mem' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨ha,hx⟩ ⟨hb,hy⟩
    exact ⟨S.add_mem ha hb,by dsimp only at hx hy; change U (a+b) = N.store (x+y); rw [map_add,map_add,hx,hy]⟩
  smul_mem' := by
    rintro c ⟨a,x⟩ ⟨ha,hx⟩
    exact ⟨S.smul_mem c ha,by dsimp only at hx; change U (c • a) = N.store (c • x); rw [map_smul,map_smul,hx]⟩

theorem mem_space (p : V × N.Carrier) : p ∈ space S U N ↔ p.1 ∈ S ∧ U p.1 = N.store p.2 :=
  Iff.rfl

theorem closed (hs : IsClosed (S : Set V)) : IsClosed (space S U N : Set (V × N.Carrier)) :=
  (hs.preimage continuous_fst).inter
    (isClosed_eq (U.continuous.comp continuous_fst) (N.store.continuous.comp continuous_snd))

theorem first_injective (hR : 0 < R) {p q : V × N.Carrier}
    (hp : p ∈ space S U N) (hq : q ∈ space S U N) (he : p.1 = q.1) : p = q :=
  Prod.ext he (N.inj hR (hp.2.symm.trans ((congrArg U he).trans hq.2)))

theorem exists_second (hα : 0 < α) (N : HolderModel n R α m ℝ) {v : V} (hv : v ∈ S)
    (hu : Regular R α m (raw (U v))) : ∃ z, (v,z) ∈ space S U N := by
  obtain ⟨z,hz⟩ := N.represent hα _ hu
  refine ⟨z,hv,HolderSpace.ext (fun x => ?_)⟩
  rw [← raw_coe,← raw_coe]
  exact (hz x.2).symm

theorem regular {p : V × N.Carrier} (hp : p ∈ space S U N) :
    Regular R α m (raw (U p.1)) := by
  rw [hp.2]
  exact N.reg _

theorem differential_mem {F : V → W} {L : V →L[ℝ] W} {p : S}
    (ht : IsClosed (T : Set W)) (hd : HasStrictFDerivAt F L p.val)
    (hf : ∀ᶠ v : S in 𝓝 p, F v.val ∈ T) (v : S) : L v.val ∈ T := by
  let _ : IsClosed (T : Set W) := ht
  have hh := T.mkQL.hasFDerivAt.comp p
    (hd.hasFDerivAt.comp p S.subtypeL.hasFDerivAt)
  have he : (fun _ : S => (0 : W ⧸ T)) =ᶠ[𝓝 p] T.mkQL ∘ F ∘ S.subtypeL :=
    hf.mono fun _ h => ((Submodule.Quotient.mk_eq_zero T).mpr h).symm
  have hz := (hh.congr_of_eventuallyEq he).unique (hasFDerivAt_const (𝕜:=ℝ) (0 : W ⧸ T) p)
  exact (Submodule.Quotient.mk_eq_zero T).mp (DFunLike.congr_fun hz v)

end CapillaryCM.Holder
