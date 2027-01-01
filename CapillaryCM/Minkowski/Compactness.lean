import CapillaryCM.Minkowski.UniformHolder
import CapillaryCM.Full.Limit

/-! # Passing the equation to the limit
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

theorem UnitFamily.subsequence (h : UnitFamily p U V β D M) :
    ∃ (α : ℝ≥0) (v : FullDisk.Solution n 1 α) (w : ℕ → ℕ), StrictMono w ∧
      ∀ x ∈ disk n 1, Tendsto (fun j => (V (w j) x,fderiv ℝ (V (w j)) x,D2 (V (w j)) x))
        atTop (𝓝 (FullDisk.lift v x,fderiv ℝ (FullDisk.lift v) x,D2 (FullDisk.lift v) x)) := by
  obtain ⟨α,C,hα,ha,hh⟩ := h.holder
  choose Z he using fun i => FullDisk.bundle ha.le (h.regular i) (h.robin i) (hh i)
  have hj (i : ℕ) := FullDisk.jet_bound_transfer zero_lt_one (h.regular i) (h.jet i) (he i)
  have hk (i : ℕ) := FullDisk.jet_norm zero_lt_one ha.le (hj i)
    ((hh i).congr (EK.D2_eq zero_lt_one (h.regular i)
      (FullDisk.lift_c2 zero_lt_one _) (he i).symm))
  obtain ⟨v,w,hw,ht⟩ := FullDisk.bounded_subsequence hα hk
  refine ⟨α,v,w,hw,fun x hx => ?_⟩
  have hl := FullDisk.eval_limit ht ⟨x,hx⟩
  simp only [FullDisk.jet_at zero_lt_one,FullDisk.lift_inclusion] at hl
  refine hl.congr fun j => ?_
  have hz := FullDisk.lift_c2 zero_lt_one (Z (w j))
  rw [disk_deriv_eq zero_lt_one hx (hz.diff hx) ((h.regular _).diff hx) (he (w j)),
    EK.D2_eq zero_lt_one hz (h.regular _) (he (w j)) hx,he _ hx]

theorem shape_limit {w : ℕ → ℕ} (hr : 0 < r) (ht : Tendsto (p ∘ w) atTop (𝓝 r))
    (hv : Tendsto (fun j => (V (w j) x,fderiv ℝ (V (w j)) x,D2 (V (w j)) x))
      atTop (𝓝 (v x,fderiv ℝ v x,D2 v x))) :
    Tendsto (fun j => shape (p (w j)) (V (w j)) x) atTop (𝓝 (shape r v x)) := by
  have hc : ContinuousAt (fun a => coefficient a x) r :=
    (((scale_smooth n).continuous.continuousAt.comp (continuousAt_id.smul continuousAt_const)).inv₀
      (scale_pos _).ne').div (continuousAt_id.pow 2) (pow_ne_zero _ hr.ne')
  have hh := hv.fst_nhds.sub (((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto _).comp
    hv.snd_nhds.fst_nhds)
  have he := ((matOf n).continuous.tendsto _).comp hv.snd_nhds.snd_nhds
  simp only [Function.comp_def,matOf_Hess] at he
  exact ((hc.tendsto.comp ht).smul he).add (hh.smul (tendsto_const_nhds (x:=(1:Mat n))))

structure DiskSolution (r : ℝ) (f u : E n → ℝ) : Prop where
  regular : ContDiff ℝ 2 u
  robin : Robin 1 u
  pd : ∀ x ∈ disk n 1, (shape r u x).PosDef
  det : ∀ x ∈ disk n 1, (shape r u x).det = f x

theorem UnitFamily.limit (h : UnitFamily p U V β D M)
    (hr : 0 < r) (ht : Tendsto p atTop (𝓝 r)) (hf : Along (disk n 1) U f) :
    ∃ u, DiskSolution r f u := by
  obtain ⟨α,v,w,hw,hv⟩ := h.subsequence
  have he (x) (hx : x ∈ disk n 1) := shape_limit hr (ht.comp hw.tendsto_atTop) (hv _ hx)
  have hg (x) (hx : x ∈ disk n 1) : Tendsto (fun i => U (w i) x) atTop (𝓝 (f x)) :=
    hf w hw.tendsto_atTop (fun _ => x) (fun _ => hx) x hx tendsto_const_nhds
  have hd (x) (hx : x ∈ disk n 1) : (shape r (FullDisk.lift v) x).det = f x :=
    tendsto_nhds_unique ((continuous_id.matrix_det.tendsto _).comp (he _ hx)) ((hg _ hx).congr fun i => (h.eq _ _ hx).symm)
  refine ⟨_,FullDisk.lift_cd zero_lt_one v,FullDisk.lift_robin zero_lt_one v,?_,hd⟩
  intro x hx
  have hp : (shape r (FullDisk.lift v) x).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto (he _ hx)
      (Eventually.of_forall fun j => h.psd (w j) _ hx)
  rw [hp.posDef_iff_det_ne_zero,hd _ hx]
  exact (h.pos.trans_le (ge_of_tendsto (hg _ hx) (Eventually.of_forall fun i => h.lower _ _ hx))).ne'

theorem disk_exists (hθ : Nonobtuse θ) (hn : 0 < n)
    (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hb : BalancedOnCap θ Φ) :
    ∃ u, DiskSolution (radius θ) (data θ Φ) u := by
  obtain ⟨T,U,hT,hU,β,D,h⟩ := regular_approx hθ hΦ hp hb
  obtain ⟨V,hV⟩ := h.solve hn
  obtain ⟨M,hm⟩ := hV.family
  exact hm.limit (radius_pos hθ.angle) ((radius_cont hθ.angle).tendsto.comp hT) hU

end CapillaryCM.Minkowski
