import CapillaryCM.Rank.Annulus

/-! # Uniform ellipticity of the linearization on the closed ball
-/
noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.FRT

open CapillaryLp CapillaryLp.RankEquation

variable {n k : ℕ} {R A C r : ℝ} {a b c x y : E n} {u v f ψ : E n → ℝ}

theorem metric_cont (n : ℕ) (R : ℝ) : ContinuousOn (gMat (n:=n)) (disk n R) := by
  have hw : C2 R (w (n:=n)) := fun x _ => w_cd2 x
  simp_rw [show gMat (n:=n) = fun x => (w x)⁻¹ • Hess w x from funext gMat_eq]
  exact ((w_smooth.continuous.continuousOn).inv₀ (fun x _ => (w_pos x).ne')).smul hw.Hess_cont

set_option maxHeartbeats 600000 in
/-- The bounds on all unit covectors and on the metric trace can be taken
with the same upper constant. -/
theorem BallEq.uniform_ellipticity (h : BallEq R k f u) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ x ∈ disk n R,
      (∀ a, rootNorm x a = 1 → l ≤ linear k u x (outer a a) ∧ linear k u x (outer a a) ≤ L) ∧
        linear k u x (gMat x) ≤ n * L := by
  let S := (disk n R ×ˢ disk n 1) ∩ {p : E n × E n | rootNorm p.1 p.2 = 1}
  have hc : Continuous (fun p : E n × E n => rootNorm p.1 p.2) :=
    (((w_smooth.continuous.comp continuous_fst).pow 2).mul
      ((continuous_snd.norm.pow 2).add ((continuous_fst.inner (𝕜:=ℝ) continuous_snd).pow 2))).sqrt
  have hs : IsCompact S := ((disk_compact n R).prod (disk_compact n 1)).inter_right
    (isClosed_eq hc continuous_const)
  have he : ContinuousOn (fun p : E n × E n => linear k u p.1 (outer p.2 p.2)) S :=
    by
      have ha : ContinuousOn (fun p : E n × E n => linear k u p.1) S :=
        h.linear_cont.comp continuous_fst.continuousOn (show MapsTo Prod.fst S (disk n R) from
          fun _ hp => hp.1.1)
      have hd : ContinuousOn (fun p : E n × E n => outer p.2 p.2) S :=
        fun _ _ => (cont_outer continuousAt_snd continuousAt_snd).continuousWithinAt
      exact ha.clm_apply hd
  obtain ⟨l,hl,hl'⟩ := compact_positive hs he (by
    intro p hp
    apply h.linear_pos hp.1.1
    intro hz
    have hh : rootNorm p.1 p.2 = 1 := hp.2
    simp [rootNorm,hz] at hh)
  obtain ⟨K,hK⟩ := hs.bddAbove_image he
  obtain ⟨T,hT⟩ := (disk_compact n R).bddAbove_image (h.linear_cont.clm_apply (metric_cont n R))
  refine ⟨l,max l (max K (T/n)),hl,le_max_left _ _,fun x hx => ⟨?_,?_⟩⟩
  · intro a ha
    have hp : (x,a) ∈ S := ⟨⟨hx,mem_disk.mpr ((norm_le_rootNorm x a).trans_eq ha)⟩,ha⟩
    have hk : linear k u x (outer a a) ≤ K := hK ⟨(x,a),hp,rfl⟩
    exact ⟨hl' (x,a) hp,hk.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have hn : (0 : ℝ) < n := by exact_mod_cast h.degree.trans (le_of_lt h.dim)
    apply le_trans (hT ⟨x,hx,rfl⟩)
    rw [mul_comm]
    exact (div_le_iff₀ hn).mp ((le_max_right _ _).trans (le_max_right _ _))

end CapillaryCM.FRT
