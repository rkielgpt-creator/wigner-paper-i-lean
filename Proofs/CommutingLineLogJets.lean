module
public import CommutingBaseJets
public import CommutingThreshold
public import CommutingScaledProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace Flandrin
open Finset Real
noncomputable section
def baseLineFirst {d:ℕ}(E b:ℝ)(x v:Fin d→ℝ)(t:ℝ):ℝ:=∑i,baseSlope E b (x i+t*v i)*v i
def baseLineSecond {d:ℕ}(E b:ℝ)(x v:Fin d→ℝ)(t:ℝ):ℝ:=∑i,baseCurvature E b (x i+t*v i)*(v i)^2
def tiltedLineFirst {d:ℕ}(E b a:ℝ)(g:ℝ→ℝ)(x v:Fin d→ℝ)(t:ℝ):ℝ:=
 baseLineFirst E b x v t-a*deriv (lineTensor g x v) t/(1+(a/E)*lineTensor g x v t)
def tiltedLineSecond {d:ℕ}(E b a:ℝ)(g:ℝ→ℝ)(x v:Fin d→ℝ)(t:ℝ):ℝ:=
 let P:=lineTensor g x v
 let L:=1+(a/E)*P t
 baseLineSecond E b x v t-a*deriv (deriv P) t/L+(a^2/E)*(deriv P t)^2/L^2
theorem tilted_line_jets {d:ℕ}{E b a:ℝ}(he:0<E)(hb:0≤b)(g:ℝ→ℝ){K:ℝ}(hg:Jet2Bound g K)
 (x v:Fin d→ℝ)(t:ℝ)(ht:∀i,0≤x i+t*v i)(hL:1+(a/E)*lineTensor g x v t≠0):
 HasDerivAt (fun s:ℝ=>logProductEnergy E b a g (x+s • v)) (tiltedLineFirst E b a g x v t) t ∧
 HasDerivAt (tiltedLineFirst E b a g x v) (tiltedLineSecond E b a g x v t) t:=by
 let P:=lineTensor g x v
 let D:=fun s:ℝ=>1+(a/E)*P s
 have hJ:=tensor_line_bounds g K hg x v
 have hP:HasDerivAt P (deriv P t) t:=(hJ.1 t).hasDerivAt
 have hP':HasDerivAt (deriv P) (deriv (deriv P) t) t:=(hJ.2.1 t).hasDerivAt
 have hDt:D t≠0:=hL
 have hD:HasDerivAt D ((a/E)*deriv P t) t:=(hP.const_mul _).const_add 1
 have hA(i):baseA E b (x i+t*v i)≠0:=by have h:=(baseA_limits he hb (ht i)).1;linarith
 have hAff(i):HasDerivAt (fun s:ℝ=>x i+s*v i) (v i) t:=by simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
 have H:HasDerivAt (fun s=>∑i,logBasePotential E b (x i+s*v i)) (baseLineFirst E b x v t) t:=
  HasDerivAt.fun_sum fun i _=>by
   simpa only [Function.comp_def] using (baseT_hasDerivAt (E:=E) (b:=b) he (hA i)).comp t (hAff i)
 have H':HasDerivAt (baseLineFirst E b x v) (baseLineSecond E b x v t) t:=by
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [Function.comp_def, sq, mul_assoc] using ((baseSlope_hasDerivAt (E:=E) (b:=b) he (hA i)).comp t (hAff i)).mul_const (v i)
 constructor
 · convert H.sub ((hD.log hL).const_mul E) using 1
   · rfl
   · change baseLineFirst E b x v t-a*deriv P t/D t=_
     field_simp [he.ne',hDt] <;> ring
 · convert H'.sub ((hP'.const_mul a).div hD hL) using 1
   · rfl
   · change baseLineSecond E b x v t-a*deriv (deriv P) t/D t+(a^2/E)*(deriv P t)^2/(D t)^2=_
     field_simp [he.ne',hDt] <;> ring
#print axioms tilted_line_jets
end
end Flandrin