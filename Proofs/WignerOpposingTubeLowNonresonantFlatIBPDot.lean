module
public import WignerOpposingTubeLowNonresonantIBPDot
public import OpposingLowSource
public import OpposingByParts
public import OpposingCutoffMultiplier
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

/-! # Boundary-flat signed g integration by parts

The actual author's ChartMask has support in the *closed* signed
annulus {1/2 <= |g| <= 2}. Smooth amplitudes and their repeated
adjoint g derivatives vanish at its endpoints by continuity from the
adjacent open regions. Do not add a false strict support hypothesis.
Use the existing first IBP theorem with precisely these endpoint
values and the same parametric recurrence. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Filter
open scoped ContDiff Interval Topology
open Flandrin.OpposingTemporal.Stationary.Low

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem paramIBPAux_tsupport_subset_dot (r A : E × ℝ → ℂ) (n : ℕ) :
    tsupport (paramIBPAuxDot r A n)⊆tsupport A := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    change tsupport (paramGDerivDot (fun p => r p*paramIBPAuxDot r A n p))⊆_
    exact (tsupport_fderiv_apply_subset ℝ
      (f:=fun p => r p*paramIBPAuxDot r A n p) ((0:E),(1:ℝ))).trans
      (tsupport_mul_subset_right.trans ih)

/-- All transformed amplitudes vanish off the actual annulus. -/
theorem paramIBPAux_annular_zero_dot {r A : E × ℝ → ℂ}
    (hA0 : ∀ (e : E) (g : ℝ), g∉gBand → A (e,g)=0)
    (n : ℕ) (e : E) (g : ℝ) (hg : g∉gBand) :
    paramIBPAuxDot r A n (e,g)=0 := by
  have hS : IsClosed ((univ:Set E) ×ˢ gBand) :=
    isClosed_univ.prod gBand_closed
  have hAs : Function.support A⊆(univ:Set E) ×ˢ gBand := by
    intro p hp
    refine ⟨mem_univ _,?_⟩
    by_contra h
    exact hp (hA0 p.1 p.2 h)
  have hAt : tsupport A⊆(univ:Set E) ×ˢ gBand :=
    closure_minimal hAs hS
  by_contra h
  exact hg (hAt (paramIBPAux_tsupport_subset_dot r A n
    (subset_tsupport _ h))).2

/-- Boundary flatness is a consequence of smoothness and the closed
annular cutoff, even if the endpoint lies in the topological support. -/
theorem paramIBPAux_annular_endpoints_dot {r A : E × ℝ → ℂ}
    (hr : ContDiff ℝ ∞ r) (hA : ContDiff ℝ ∞ A)
    (hA0 : ∀ (e : E) (g : ℝ), g∉gBand → A (e,g)=0)
    (n : ℕ) (e : E) :
    paramIBPAuxDot r A n (e,-2)=0 ∧ paramIBPAuxDot r A n (e,-(1/2))=0 ∧
      paramIBPAuxDot r A n (e,1/2)=0 ∧ paramIBPAuxDot r A n (e,2)=0 := by
  let F (g : ℝ) := paramIBPAuxDot r A n (e,g)
  have hF : Continuous F := (paramIBPAux_smooth_dot hr hA n).continuous.comp
    (continuous_const.prodMk continuous_id)
  let Z := {g : ℝ | F g=0}
  have hZ : IsClosed Z := isClosed_eq hF continuous_const
  have hneg : Iio (-2:ℝ)⊆Z := by
    intro g hg
    apply paramIBPAux_annular_zero_dot hA0
    intro h
    have h' := (abs_le.mp h.2).1
    exact (not_lt_of_ge h') (mem_Iio.mp hg)
  have hpos : Ioi (2:ℝ)⊆Z := by
    intro g hg
    apply paramIBPAux_annular_zero_dot hA0
    intro h
    have h' := (abs_le.mp h.2).2
    exact (not_lt_of_ge h') (mem_Ioi.mp hg)
  have hgap : Ioo (-(1/2):ℝ) (1/2)⊆Z := by
    intro g hg
    apply paramIBPAux_annular_zero_dot hA0
    intro h
    exact (not_lt_of_ge h.1) (abs_lt.mpr hg)
  have h₁ := closure_minimal hneg hZ
  rw [closure_Iio] at h₁
  have h₂ := closure_minimal hpos hZ
  rw [closure_Ioi] at h₂
  have h₃ := closure_minimal hgap hZ
  rw [closure_Ioo (by norm_num : (-(1/2):ℝ)≠1/2)] at h₃
  exact ⟨h₁ le_rfl,h₃ ⟨le_rfl,by norm_num⟩,h₃ ⟨by norm_num,le_rfl⟩,h₂ le_rfl⟩

/-- Exact phase-preserving identity when all adjoint derivatives have
zero endpoint values; in particular both signed physical annuli. -/
theorem paramIBP_wave_flat_identity_dot {r A : E × ℝ → ℂ}
    (hr : ContDiff ℝ ∞ r) (hA : ContDiff ℝ ∞ A)
    (e : E) {a b L : ℝ} {θ d : ℝ → ℝ}
    (hEnds : ∀ n : ℕ, paramIBPAuxDot r A n (e,a)=0 ∧
      paramIBPAuxDot r A n (e,b)=0)
    (hθ : ∀ g∈[[a,b]], HasDerivAt θ (L*d g) g)
    (hd : ContinuousOn d [[a,b]])
    (hm : ∀ g∈[[a,b]], r (e,g)*(d g:ℂ)=1) (N : ℕ) :
    ((L:ℂ)*Complex.I)^N*
      (∫ g in a..b, A (e,g)*Flandrin.OpposingCutoff.wave (θ g)) =
    (-1:ℂ)^N*(∫ g in a..b,
      paramIBPAuxDot r A N (e,g)*Flandrin.OpposingCutoff.wave (θ g)) := by
  let W (g : ℝ) := Flandrin.OpposingCutoff.wave (θ g)
  let W' (g : ℝ) := W g*((L*d g:ℝ):ℂ)*Complex.I
  let z : ℂ := (L:ℂ)*Complex.I
  have hW (g : ℝ) (hg : g∈[[a,b]]) : HasDerivAt W (W' g) g := by
    unfold W' W Flandrin.OpposingCutoff.wave
    convert ((hθ g hg).ofReal_comp.mul_const Complex.I).cexp using 1 <;> ring
  have hθc : ContinuousOn θ [[a,b]] :=
    fun g hg => (hθ g hg).continuousAt.continuousWithinAt
  have hIc : ContinuousOn W' [[a,b]] := by
    unfold W' W
    exact ((Flandrin.OpposingCutoff.wave_continuous.comp_continuousOn hθc).mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hd))).mul continuousOn_const
  have hstep (g : ℝ) (hg : g∈[[a,b]]) : r (e,g)*W' g=z*W g := by
    unfold W' z
    push_cast
    calc
      _ = (r (e,g)*(d g:ℂ))*((L:ℂ)*Complex.I*W g) := by ring
      _ = _ := by rw [hm g hg,one_mul]
  have hsl : ContDiff ℝ ∞ (fun g : ℝ => (e,g)) := contDiff_const.prodMk contDiff_id
  change z^N*(∫ g in a..b, A (e,g)*W g)=
    (-1:ℂ)^N*(∫ g in a..b, paramIBPAuxDot r A N (e,g)*W g)
  induction N with
  | zero => simp [paramIBPAuxDot]
  | succ n ih =>
    let F := paramIBPAuxDot r A n
    have hF := paramIBPAux_smooth_dot hr hA n
    have hP := hr.mul hF
    have hd' (g : ℝ) (_hg : g∈[[a,b]]) :
        HasDerivAt (fun t => r (e,t)*F (e,t)) (paramIBPAuxDot r A (n+1) (e,g)) g := by
      change HasDerivAt (fun t => r (e,t)*F (e,t))
        (paramGDerivDot (fun p => r p*F p) (e,g)) g
      rw [paramGDeriv_slice_dot hP]
      exact ((hP.comp hsl).differentiable (by simp) g).hasDerivAt
    have hi : IntervalIntegrable (fun g => paramIBPAuxDot r A (n+1) (e,g)) volume a b :=
      ((paramIBPAux_smooth_dot hr hA (n+1)).comp hsl).continuous.intervalIntegrable _ _
    have hOnce := Flandrin.OpposingByParts.once hW hIc.intervalIntegrable hstep hd' hi
      (hEnds n).1 (hEnds n).2
    calc
      _ = z*(z^n*(∫ g in a..b,A (e,g)*W g)) := by rw [pow_succ]; ring
      _ = z*((-1:ℂ)^n*(∫ g in a..b,F (e,g)*W g)) := by rw [ih]
      _ = (-1:ℂ)^n*(z*(∫ g in a..b,F (e,g)*W g)) := by ring
      _ = _ := by rw [hOnce,pow_succ]; ring

end
#print axioms paramIBPAux_tsupport_subset_dot
#print axioms paramIBPAux_annular_zero_dot
#print axioms paramIBPAux_annular_endpoints_dot
#print axioms paramIBP_wave_flat_identity_dot
end Wigner.Opposing.Tube
