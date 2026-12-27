module
public import WignerSupplementOneAxisRawCurveDot

@[expose] public section

/-! # Genuine nondegenerate normalized chart

The off-diagonal sum isolates the commutator direction, the
diagonal/lower combination isolates the second direction, and
the remaining lower entry isolates the cubic direction after using
the time coordinate.  Injectivity uses exactly ε,σ,k,η nonzero.
The compactification endpoints will be handled by continuity, not
by an unjustified assertion that a degenerate chart is injective. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet
open scoped Matrix Matrix.Norms.Operator

theorem lineV_offsum_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineV e σ k η r 0 1+b e*lineV e σ k η r 1 0=
      (-16*e*b e*σ^2*k*η^3)*r 3 := by
  unfold lineV lineBasisX lineBasisY lineBasisW lineBasisZ
  rw [A_entries,B_entries,lineComm_entries_dot]
  norm_num [lineC_eq_dot,b] <;> ring

theorem lineV_diag_sub_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineV e σ k η r 0 0-(e/2)*lineV e σ k η r 1 0 =
      (2*σ*k*η^2*e)*r 1+(4*σ^2*k*η^3*e^2)*r 3 := by
  unfold lineV lineBasisX lineBasisY lineBasisW lineBasisZ
  rw [A_entries,B_entries,lineComm_entries_dot]
  norm_num [lineC_eq_dot,b] <;> ring

theorem lineV_lower_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineV e σ k η r 1 0 =
      (-2*σ*η)*r 0+(2*σ*k*η^2*(-1+2*lineC e))*r 1+
      (2*σ^2*η^3)*r 2+(-8*e*σ^2*k*η^3)*r 3 := by
  unfold lineV lineBasisX lineBasisY lineBasisW lineBasisZ
  rw [A_entries,B_entries,lineComm_entries_dot]
  norm_num [lineC_eq_dot,b] <;> ring

theorem lineRawChart_trace_dot (e σ k η : ℝ) (r : LineRawPoint) :
    lineTrace (lineRawChart e σ k η r).1=2*lineRawA e σ k η r := by
  have hv := lineV_trace_dot e σ k η r
  unfold lineTrace at hv ⊢
  simp [lineRawChart,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply]
  linarith only [hv]

theorem lineRawChart_injective_dot {e σ k η : ℝ}
    (he : e≠0) (hσ : σ≠0) (hk : k≠0) (hη : η≠0) :
    Function.Injective (lineRawChart e σ k η) := by
  intro r s h
  have ht := congrArg Prod.snd h
  change η*r 0=η*s 0 at ht
  have h0 : r 0=s 0 := mul_left_cancel₀ hη ht
  have hm := congrArg Prod.fst h
  have htrace := congrArg lineTrace hm
  rw [lineRawChart_trace_dot,lineRawChart_trace_dot] at htrace
  have hA : lineRawA e σ k η r=lineRawA e σ k η s := by linarith
  change lineRawA e σ k η r • (1:M)+lineV e σ k η r=
    lineRawA e σ k η s • (1:M)+lineV e σ k η s at hm
  rw [hA] at hm
  have hv := add_left_cancel hm
  have hz := congrArg (fun T : M => T 0 1+b e*T 1 0) hv
  change lineV e σ k η r 0 1+b e*lineV e σ k η r 1 0=
    lineV e σ k η s 0 1+b e*lineV e σ k η s 1 0 at hz
  rw [lineV_offsum_dot,lineV_offsum_dot] at hz
  have hb : b e≠0 := by unfold b; positivity
  have hcoef₃ : -16*e*b e*σ^2*k*η^3≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) he) hb) (pow_ne_zero _ hσ)) hk) (pow_ne_zero _ hη)
  have h3 : r 3=s 3 := mul_left_cancel₀ hcoef₃ hz
  have ha := congrArg (fun T : M => T 0 0-(e/2)*T 1 0) hv
  change lineV e σ k η r 0 0-(e/2)*lineV e σ k η r 1 0=
    lineV e σ k η s 0 0-(e/2)*lineV e σ k η s 1 0 at ha
  rw [lineV_diag_sub_dot,lineV_diag_sub_dot,h3] at ha
  have hcoef₁ : 2*σ*k*η^2*e≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ) hk)
      (pow_ne_zero _ hη)) he
  have h1 : r 1=s 1 := mul_left_cancel₀ hcoef₁ (add_right_cancel ha)
  have hl := congrArg (fun T : M => T 1 0) hv
  change lineV e σ k η r 1 0=lineV e σ k η s 1 0 at hl
  rw [lineV_lower_dot,lineV_lower_dot,h0,h1,h3] at hl
  have h2' : (2*σ^2*η^3)*r 2=(2*σ^2*η^3)*s 2 := by linarith only [hl]
  have hcoef₂ : 2*σ^2*η^3≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hσ)) (pow_ne_zero _ hη)
  have h2 : r 2=s 2 := mul_left_cancel₀ hcoef₂ h2'
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem lineCorrectChart_injective_dot {e σ k η : ℝ}
    (he : e≠0) (hσ : σ≠0) (hk : k≠0) (hη : η≠0)
    (hc : lineCubicScale σ≠0) :
    Function.Injective (lineCorrectChart e σ k η) := by
  intro r s h
  have hh := lineRawChart_injective_dot he hσ hk hη h
  have h' := congrArg (lineCorrect σ) hh
  simpa only [lineCorrect_uncorrect_dot hc] using h'

#print axioms lineV_offsum_dot
#print axioms lineV_diag_sub_dot
#print axioms lineV_lower_dot
#print axioms lineRawChart_trace_dot
#print axioms lineRawChart_injective_dot
#print axioms lineCorrectChart_injective_dot
end Wigner.SupplementLine
end
