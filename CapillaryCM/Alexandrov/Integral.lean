import CapillaryCM.Alexandrov.Derivative
import CapillaryCM.Alexandrov.Green

/-! # The second variation under the integral sign
-/
noncomputable section

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryCM.Alexandrov

open CapillaryLp CapillaryLp.DiskSpace

variable {n k m j : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {u v w₀ f : E n → ℝ} {b d g w : E n → ℝ} {A B : E n → DualMat n} {t : ℝ}

open Matrix CapillaryCM.Round CapillaryLp.Wide

theorem differentiate_zero {F G : ℝ → E n → ℝ} (hF : ∀ t, ContinuousOn (F t) (disk n R))
    (hG : ContinuousOn (Function.uncurry G) (univ ×ˢ disk n R))
    (hd : ∀ x ∈ disk n R, ∀ t, HasDerivAt (fun r => F r x) (G t x) t)
    (hz : ∀ t, ∫ x in disk n R, F t x = 0) : ∫ x in disk n R, G 0 x = 0 := by
  let I := Icc (-1:ℝ) 1
  have hc := disk_compact n R
  have hs : IsCompact I := isCompact_Icc
  have hb : ContinuousOn (Function.uncurry G) (I ×ˢ disk n R) :=
    hG.mono (prod_mono (subset_univ _) Subset.rfl)
  obtain ⟨C,hC⟩ := (hs.prod hc).exists_bound_of_continuousOn hb
  have hh : ContinuousOn (G 0) (disk n R) := hG.comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨mem_univ _,hx⟩)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (disk n R)) (F:=F) (F':=G) (bound:=fun _ => C)
    (show I ∈ 𝓝 (0:ℝ) from Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun r => (hF r).aestronglyMeasurable hc.measurableSet)
    ((hF 0).integrableOn_compact hc) (hh.aestronglyMeasurable hc.measurableSet)
    ((ae_restrict_mem hc.measurableSet).mono fun x hx t ht => hC (t,x) ⟨ht,hx⟩)
    (continuousOn_const.integrableOn_compact hc)
    ((ae_restrict_mem hc.measurableSet).mono fun x hx t _ => hd x hx t)
  exact he.2.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall hz))

def variation (m : ℕ) (g v b : E n → ℝ) (t : ℝ) (x : E n) :=
  (m:ℝ) * (scale x^(n+1) *
    (b x * two m (tensorMat g x + t • tensorMat v x) (tensorMat v x) (tensorMat v x) -
     v x * two m (tensorMat g x + t • tensorMat v x) (tensorMat b x) (tensorMat v x)))

private theorem compose_three {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → X → X → ℝ) (h : Continuous (fun p : X × X × X => F p.1 p.2.1 p.2.2))
    {U V W : ℝ × E n → X} {p : ℝ × E n}
    (hu : ContinuousAt U p) (hv : ContinuousAt V p) (hw : ContinuousAt W p) :
    ContinuousAt (fun z : ℝ × E n => F (U z + z.1 • V z) (W z) (V z)) p := by
  let J (z : ℝ × E n) := (U z + z.1 • V z,W z,V z)
  have hc : ContinuousAt J p :=
    (hu.add (continuousAt_fst.smul hv)).prodMk (hw.prodMk hv)
  exact (h.continuousAt (x:=J p)).comp hc

private theorem two_along (hg : Test R g) (hv : Test R v) (hf : Test R f) (m : ℕ)
    (p : ℝ × E n) (hp : p.2 ∈ disk n R) :
    ContinuousAt (fun z : ℝ × E n => two m (tensorMat g z.2 + z.1 • tensorMat v z.2)
      (tensorMat f z.2) (tensorMat v z.2)) p := by
  have hc (u : E n → ℝ) (hu : Test R u) :
      ContinuousAt (fun z : ℝ × E n => tensorMat u z.2) p :=
    (tensorMat_cont (hu.reg _ hp)).comp continuousAt_snd
  exact compose_three (X:=Mat n) (two m) (two_cont m) (hc g hg) (hc v hv) (hc f hf)

theorem variation_cont (hg : Test R g) (hv : Test R v) (hb : Test R b) (m : ℕ) :
    ContinuousOn (Function.uncurry (variation m g v b)) (univ ×ˢ disk n R) := by
  intro p hp
  have ha : ContinuousAt (fun z : ℝ × E n => b z.2) p :=
    (hb.reg _ hp.2).continuousAt.comp continuousAt_snd
  have hc : ContinuousAt (fun z : ℝ × E n => v z.2) p :=
    (hv.reg _ hp.2).continuousAt.comp continuousAt_snd
  have hl : ContinuousAt (fun z : ℝ × E n => scale z.2 ^ (n+1)) p :=
    ((scale_smooth n).continuous.comp continuous_snd).continuousAt.pow _
  have hx := (ha.mul (two_along hg hv hv m p hp.2)).sub (hc.mul (two_along hg hv hb m p hp.2))
  exact ((continuousAt_const (y:=(m:ℝ))).mul (hl.mul hx)).continuousWithinAt

theorem variation_deriv (hg : Test R g) (hv : Test R v) (hm : 1 ≤ m) (hmn : m < n)
    (b : E n → ℝ) (hx : x ∈ disk n R) (t : ℝ) :
    HasDerivAt (fun r => interiorTerm (m+1) (g+r • v) v b x) (variation m g v b t x) t := by
  have ha : HasDerivAt (fun r : ℝ => tensorMat g x + r • tensorMat v x) (tensorMat v x) t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (tensorMat v x)).const_add (tensorMat g x)
  have hd := (((two_hasDeriv hm hmn ha (tensorMat v x)).const_mul (b x)).sub
    ((two_hasDeriv hm hmn ha (tensorMat b x)).const_mul (v x))).const_mul (scale x ^ (n+1))
  simp only [interiorTerm,tensorMat_add (hg.reg _ hx) (hv.reg _ hx)]
  convert hd using 1
  unfold variation
  ring

end CapillaryCM.Alexandrov
