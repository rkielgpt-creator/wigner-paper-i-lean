module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import JointInterval
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Basic

@[expose] public section
/-! Removable divided difference for the planar chord integral.
Right differentiation follows ChordMomentJoint at 91394018. -/
open Set Metric Filter MeasureTheory
open scoped Topology Interval
noncomputable section
namespace Wigner.Strip.Interior
variable {U V : Set ℂ} {X : ℂ → ℂ → ℂ}

/-- The w derivative is obtained by applying the total derivative to (0,1). -/
lemma analyticOnNhd_deriv_right {T : Set (ℂ × ℂ)}
    (hX : AnalyticOnNhd ℂ (Function.uncurry X) T) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deriv (X p.1) p.2) T := by
  intro p hp
  let L := ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)
  refine ((L.analyticAt _).comp (hX p hp).fderiv).congr ?_
  filter_upwards [(hX p hp).eventually_analyticAt] with q hq
  exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv.symm


def seg (x y : ℂ) (s : ℝ) := x + (s:ℂ) * (y-x)

lemma seg_mem (hV : Convex ℝ V) {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V)
    {s : ℝ} (hs : s ∈ [[(0:ℝ),1]]) : seg x y s ∈ V := by
  rw [uIcc_of_le zero_le_one] at hs
  have h := hV hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  rw [Complex.real_smul, Complex.real_smul] at h
  convert h using 1
  unfold seg
  push_cast
  ring

def dd (g : ℂ → ℂ) (x y : ℂ) := ∫ s : ℝ in 0..1, deriv g (seg x y s)

lemma dd_mul {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g V) (hV : Convex ℝ V)
    {x y : ℂ} (hx : x ∈ V) (hy : y ∈ V) :
    dd g x y * (y-x) = g y - g x := by
  have hd (s : ℝ) (hs : s ∈ [[(0:ℝ),1]]) :
      HasDerivAt (fun t => g (seg x y t)) (deriv g (seg x y s) * (y-x)) s := by
    have h : HasDerivAt (fun z : ℂ => x + z * (y-x)) (y-x) (s:ℂ) := by
      simpa using (((hasDerivAt_id' (s:ℂ)).mul_const (y-x)).const_add x)
    have hg1 : HasDerivAt g (deriv g (seg x y s)) (x + (s:ℂ)*(y-x)) :=
      (hg _ (seg_mem hV hx hy hs)).differentiableAt.hasDerivAt
    have hh := HasDerivAt.comp (h := fun z : ℂ => x + z*(y-x)) (s:ℂ) hg1 h
    exact HasDerivAt.comp_ofReal (z := s) hh
  have hc : ContinuousOn (fun s => deriv g (seg x y s) * (y-x)) [[(0:ℝ),1]] :=
    (hg.deriv.continuousOn.comp (show Continuous (seg x y) by unfold seg; fun_prop).continuousOn
      (fun _ hs => seg_mem hV hx hy hs)).mul continuousOn_const
  rw [dd, ← intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    hc.intervalIntegrable]
  simp [seg]

#print axioms dd_mul
variable {g : ℂ → ℂ → ℂ} {y : ℂ → ℂ}
theorem joint_dd (hU : IsOpen U) (ho : IsOpen V) (hV : Convex ℝ V)
    (hg : AnalyticOnNhd ℂ (Function.uncurry g) (U ×ˢ V))
    (hy : AnalyticOnNhd ℂ y U) (hm : MapsTo y U V) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => dd (g p.1) p.2 (y p.1)) (U ×ˢ V) := by
  have hD := analyticOnNhd_deriv_right hg
  apply joint_interval hU ho (F := fun p s => deriv (g p.1) (seg p.2 (y p.1) s))
  · let T := (U ×ˢ V) ×ˢ [[(0:ℝ),1]]
    have hc : ContinuousOn (fun z : (ℂ × ℂ) × ℝ => y z.1.1) T :=
      hy.continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn fun _ hz => hz.1.1
    have hs : ContinuousOn (fun z : (ℂ × ℂ) × ℝ => seg z.1.2 (y z.1.1) z.2) T := by
      unfold seg
      have hx : ContinuousOn (fun z : (ℂ × ℂ) × ℝ => z.1.2) T := (continuous_snd.comp continuous_fst).continuousOn
      exact hx.add ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul (hc.sub hx))
    exact hD.continuousOn.comp ((continuous_fst.comp continuous_fst).continuousOn.prodMk hs)
      fun _ hz => ⟨hz.1.1, seg_mem hV hz.1.2 (hm hz.1.1) hz.2⟩
  · intro s hs p hp
    have h : AnalyticAt ℂ (fun q : ℂ × ℂ => seg q.2 (y q.1) s) p :=
      analyticAt_snd.fun_add (analyticAt_const.fun_mul
        (((hy _ hp.1).fun_comp analyticAt_fst).fun_sub analyticAt_snd))
    exact (hD (p.1,seg p.2 (y p.1) s) ⟨hp.1, seg_mem hV hp.2 (hm hp.1) hs⟩).fun_comp (f := fun q : ℂ × ℂ => (q.1, seg q.2 (y q.1) s)) (analyticAt_fst.prod h)

#print axioms joint_dd
end Wigner.Strip.Interior

