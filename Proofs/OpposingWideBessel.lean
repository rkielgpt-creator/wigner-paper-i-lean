module
public import OpposingLowWideBound
public import OpposingShellAssembly
public import OpposingShellSum

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingShell Flandrin.InverseCutoff Flandrin.OpposingCutoff.Small
open scoped ComplexInnerProductSpace Real

def wideCutSymbol (w : Cutoff 4) : Symbol (Xspace 4) where
  value x := (w.fn x : ℂ)
  measurable := Complex.measurable_ofReal.comp w.meas
  bound x := by rw [Complex.norm_real,Real.norm_eq_abs]; exact w.bound x

theorem wide_cutoff_bessel {P : ℤ → Cutoff 4} {C : ℝ}
    (h : Overlap (fun i => wideCutSymbol (P i)) C) :
    Bessel (fun i => (P i).position) C := by
  let U : Flandrin.OpposingShell.Unitary (volume : Measure (Xspace 4)) :=
    LinearIsometryEquiv.refl ℂ (PhysicalH 4)
  have he (i : ℤ) : (P i).position = (wideCutSymbol (P i)).cutoff U := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [(P i).position_ae f,(wideCutSymbol (P i)).ae_action f] with x hx hy
    exact hx.trans hy.symm
  simp_rw [he]
  exact h.analysis U

theorem wide_transform_adjoint (e : ℝ) (P : PhysOp 4) :
    (transform 4 e P).adjoint = reverse (turn 4 e) P.adjoint := by
  change (reverse (turn 4 e) P).adjoint = _
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right,reverse_pair,
    ← inner_conj_symm (reverse (turn 4 e) P g) f,reverse_pair,ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]

theorem wide_swap_bessel {P : ℤ → PhysOp 4} {C : ℝ}
    (h : Bessel P C) (e : ℝ) :
    Bessel (fun i => (transform 4 e (P i)).adjoint) C := by
  refine ⟨h.nonneg,?_⟩
  intro s f
  simp only [wide_transform_adjoint, reverse_apply,ContinuousLinearMap.adjoint_adjoint,
    conj_norm, LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map,conj_norm] using h.square s (turn 4 e (star f))

#print axioms wide_cutoff_bessel
#print axioms wide_transform_adjoint
#print axioms wide_swap_bessel
end Wigner.Opposing.Tube
