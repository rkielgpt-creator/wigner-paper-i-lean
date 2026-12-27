module
public import CommutingLineLogJets
public import CommutingLogCurvature
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
namespace Flandrin
open Real Finset Filter Set
open scoped Topology
noncomputable section
theorem log_denominator_lower {d:ℕ}{E a K:ℝ}(he:0<E)(ha:0≤a)(g:ℝ→ℝ)(hg:Jet2Bound g K)
 (hd:(a/E)*(4*K)^d≤1/2)(x v:Fin d→ℝ)(t:ℝ):
 1/2≤1+(a/E)*lineTensor g x v t:=by
 have h:=((tensor_line_bounds g K hg x v).2.2 t).1
 have H:=mul_le_mul_of_nonneg_left (abs_le.mp h).1 (div_nonneg ha he.le)
 linarith
theorem tilted_line_convex {d:ℕ}{E b a K:ℝ}(he:0<E)(hb:0≤b)(hb1:b≤1)(ha:0≤a)
 (g:ℝ→ℝ)(hg:Jet2Bound g K)(hzero:∀u,E<u→g u=0)
 (hd:(a/E)*(4*K)^d≤1/2)(hgrowth:2*a*(4*K)^d≤b*exp (-1)/(2*E))
 (x v:Fin d→ℝ)(hx:∀s∈Icc (0:ℝ) 1,∀i,0≤x i+s*v i):
 ConvexOn ℝ (Icc (0:ℝ) 1) (fun t=>logProductEnergy E b a g (x+t • v)):=by
 let P:=lineTensor g x v
 let D:=fun t=>1+(a/E)*P t
 have HD(t:ℝ):1/2≤D t:=log_denominator_lower he ha g hg hd x v t
 have HH(t:ℝ)(h:t∈Icc (0:ℝ) 1):=tilted_line_jets he hb g hg x v t (hx t h) (by have :=HD t;change _≠0;change D t≠0;linarith)
 apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) (fun t ht=>(HH t ht).1.continuousAt.continuousWithinAt)
   (fun t ht=>(HH t (interior_subset ht)).1.hasDerivWithinAt) (fun t ht=>(HH t (interior_subset ht)).2.hasDerivWithinAt)
 intro t ht
 have ht0:=hx t (interior_subset ht)
 change 0≤baseLineSecond E b x v t-a*deriv (deriv P) t/D t+(a^2/E)*(deriv P t)^2/(D t)^2
 apply logCurvature_lower he ha (HD t)
 by_cases hall:∀i,x i+t*v i≤E
 · let V:=∑i,(v i)^2
   have hV:0≤V:=sum_nonneg fun i _=>sq_nonneg _
   have hP:=((tensor_line_bounds g K hg x v).2.2 t).2.2
   calc 2*a*|deriv (deriv P) t|≤2*a*((4*K)^d*V):=mul_le_mul_of_nonneg_left hP (by positivity)
        _≤b*exp (-1)/(2*E)*V:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hgrowth hV
        _≤baseLineSecond E b x v t:=by
          unfold V baseLineSecond;rw [Finset.mul_sum];exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (baseCurvature_bulk he hb hb1 (ht0 i) (hall i)) (sq_nonneg _)
 · obtain ⟨i,hi⟩:=not_forall.mp hall
   have HH:∀ᶠ s in 𝓝 t,E<x i+s*v i:=(show Continuous (fun s:ℝ=>x i+s*v i) by fun_prop).continuousAt.eventually (Ioi_mem_nhds (lt_of_not_ge hi))
   have hz:P=ᶠ[𝓝 t] (fun _=>0):=by
    filter_upwards [HH] with u hu;exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero _ hu)
   have hdd:deriv (deriv P) t=0:=by
    have e:=hz.iteratedDeriv_eq 2
    simpa [iteratedDeriv_succ,iteratedDeriv_zero] using e
   rw [hdd,abs_zero,mul_zero];apply sum_nonneg;intro i _;exact mul_nonneg (baseCurvature_nonneg he hb (ht0 i)) (sq_nonneg _)
#print axioms log_denominator_lower
#print axioms tilted_line_convex
end
end Flandrin