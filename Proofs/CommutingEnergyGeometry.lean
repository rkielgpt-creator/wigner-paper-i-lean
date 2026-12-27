module
public import CommutingOrthantConvex
public import CommutingGradientSupport

@[expose] public section
namespace Flandrin
open Real Set Finset
noncomputable section
theorem logEnergy_orthant_diff {d:ℕ}{E b a K:ℝ}(he:0<E)(hb:0≤b)(ha:0≤a)
 (g:ℝ→ℝ)(hg:Jet2Bound g K)(hd:(a/E)*(4*K)^d≤1/2)(y:Fin d→ℝ)(hy:∀i,0≤y i):
 DifferentiableAt ℝ (logProductEnergy (d:=d) E b a g) y:=by
 classical
 let f:=fun i:Fin d=>fun z:Fin d→ℝ=>g (z i)
 have h(i):DifferentiableAt ℝ (f i) y:=(hg.diff (y i)).comp y (differentiableAt_apply i y)
 have p(I:Finset (Fin d)):DifferentiableAt ℝ (fun z=>∏i∈I,f i z) y:=by
  induction I using Finset.induction_on with
  | empty=>simp
  | @insert i I hi IH=>simpa only [prod_insert hi] using (h i).fun_mul IH
 have H:DifferentiableAt ℝ (fun z:Fin d→ℝ=>∑i,logBasePotential E b (z i)) y:=by
  exact DifferentiableAt.fun_sum (u:=univ) (A:=fun i=>fun z:Fin d→ℝ=>logBasePotential E b (z i))
   (fun i _=>(baseT_hasDerivAt he (by have h:=(baseA_limits he hb (hy i)).1;linarith)).differentiableAt.comp y (differentiableAt_apply i y))
 have hn:1+(a/E)*∏i,g (y i)≠0:=by
  have h:=log_denominator_lower he ha g hg hd y 0 0
  simp [lineTensor] at h;linarith
 exact H.sub ((((p univ).const_mul (a/E)).const_add 1).log hn |>.const_mul E)
theorem line_of_orthant_pair {d:ℕ}(x y:Fin d→ℝ)(hx:∀i,0≤x i)(hy:∀i,0≤y i)(s:ℝ)(hs:s∈Icc (0:ℝ) 1)(i:Fin d):
 0≤y i+s*(x i-y i):=by nlinarith [mul_nonneg hs.1 (hx i),mul_nonneg (sub_nonneg.mpr hs.2) (hy i)]
theorem logEnergy_tangent {d:ℕ}{E b a K:ℝ}(he:0<E)(hb:0≤b)(hb1:b≤1)(ha:0≤a)
 (g:ℝ→ℝ)(hg:Jet2Bound g K)(hz:∀u,E<u→g u=0)
 (hd:(a/E)*(4*K)^d≤1/2)(hgrowth:2*a*(4*K)^d≤b*exp (-1)/(2*E))
 (x y:Fin d→ℝ)(hx:∀i,0≤x i)(hy:∀i,0≤y i):
 let F:=logProductEnergy (d:=d) E b a g
 F y+cutDot (orthantGrad F y) (x-y)≤F x:=by
 apply line_tangent_support
 · exact logEnergy_orthant_diff he hb ha g hg hd y hy
 · exact tilted_line_convex he hb hb1 ha g hg hz hd hgrowth y (x-y) (line_of_orthant_pair x y hx hy)
theorem logEnergy_gradient_bound {d:ℕ}{E b a K:ℝ}(he:0<E)(hb:0≤b)(ha:0≤a)
 (g:ℝ→ℝ)(hg:Jet2Bound g K)(hd:(a/E)*(4*K)^d≤1/2)(y:Fin d→ℝ)(hy:∀i,0≤y i)(i:Fin d):
 let v:=orthantGrad (logProductEnergy (d:=d) E b a g) y i
 1-(b+2*a*(4*K)^d)≤v∧v≤1+(b+2*a*(4*K)^d):=by
 classical
 let v:Fin d→ℝ:=Pi.single i 1
 let F:=logProductEnergy (d:=d) E b a g
 have hB:=baseSlope_limits he hb (hy i)
 have slope:baseLineFirst E b y v 0=baseSlope E b (y i):=by simp [baseLineFirst,v,Pi.single_apply]
 have hd0:=log_denominator_lower he ha g hg hd y v 0
 let D:=1+(a/E)*lineTensor g y v 0
 have hp:0<D:=by change 1/2≤D at hd0;linarith
 have hjet:=tilted_line_jets he hb g hg y v 0 (fun j=>by simpa using hy j) hp.ne'
 have ht:HasDerivAt (fun s:ℝ=>y+s • v) v 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
 have hf:DifferentiableAt ℝ F (y+(0:ℝ) • v):=by simpa [F] using logEnergy_orthant_diff he hb ha g hg hd y hy
 have hh:=hf.hasFDerivAt.comp_hasDerivAt 0 ht
 have eq:orthantGrad F y i=tiltedLineFirst E b a g y v 0:=by
  simpa [orthantGrad,v] using hh.unique hjet.1
 have hsq:∑j,(v j)^2=1:=by simp [v,Pi.single_apply]
 have hP:|deriv (lineTensor g y v) 0|≤(4*K)^d:=by
  simpa [hsq] using ((tensor_line_bounds g K hg y v).2.2 0).2.1
 have q:|a*deriv (lineTensor g y v) 0/D|≤2*a*(4*K)^d:=by
  rw [abs_div,abs_mul,abs_of_nonneg ha,abs_of_pos hp,div_le_iff₀ hp]
  have hn:0≤a*(4*K)^d:=mul_nonneg ha ((abs_nonneg _).trans hP)
  change 1/2≤D at hd0
  nlinarith [mul_le_mul_of_nonneg_left hP ha,mul_nonneg hn (sub_nonneg.mpr hd0)]
 dsimp only
 rw [eq];unfold tiltedLineFirst;rw [slope];change _≤baseSlope E b (y i)-a*deriv (lineTensor g y v) 0/D∧_
 constructor <;> linarith [(abs_le.mp q).1,(abs_le.mp q).2,hB.1,hB.2]
#print axioms logEnergy_tangent
#print axioms logEnergy_gradient_bound
end
end Flandrin