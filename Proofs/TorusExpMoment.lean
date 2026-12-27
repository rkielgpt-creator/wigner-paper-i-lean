module
public import FockFourier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace Flandrin
open Complex Finset MeasureTheory NormedSpace
open scoped BigOperators ComplexConjugate Nat
noncomputable section
theorem norm_phaseMon (n:ℤ) (t:TorusOne) : ‖phaseMon n t‖=1 := Circle.norm_coe _
theorem phaseExp_moment (k l:ℕ) (y:ℂ) :
    ∫t:TorusOne, Complex.exp (y*phaseMon 1 t) * phaseMon l t * conj (phaseMon k t) ∂AddCircle.haarAddCircle =
    if l≤k then y^(k-l)/(k-l)! else 0 := by
  classical
  let c (n:ℕ) := y^n/(Nat.factorial n:ℂ)
  let f (n:ℕ) (t:TorusOne) := c n*(phaseMon ((n+l:ℕ):ℤ) t *conj (phaseMon k t))
  have he (t:TorusOne) : HasSum (fun n=>f n t) (Complex.exp (y*phaseMon 1 t)*phaseMon l t*conj (phaseMon k t)) := by
    have h:=((expSeries_div_hasSum_exp (y*phaseMon 1 t)).mul_right (phaseMon l t)).mul_right (conj (phaseMon k t))
    rw [←Complex.exp_eq_exp_ℂ] at h
    refine h.congr_fun fun n=>?_
    dsimp [f,c]; rw [mul_pow,phaseMon_pow,show phaseMon ((n:ℤ)+(l:ℤ)) t=phaseMon n t * phaseMon l t by simpa [phaseMon] using (AddCircle.fourier_add (m:=(n:ℤ)) (n:=(l:ℤ)) (x:=t))]
    ring
  have hi (n:ℕ) : Integrable (f n) AddCircle.haarAddCircle :=
    (continuous_const.mul ((phaseMon_cont _).mul (Complex.continuous_conj.comp (phaseMon_cont _)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : Summable fun n=>∫ t:TorusOne,‖f n t‖ ∂AddCircle.haarAddCircle := by
    simpa [f,c,norm_mul,norm_conj,norm_phaseMon,Measure.real] using (norm_expSeries_div_summable y)
  have ht:=hasSum_integral_of_summable_integral_norm hi hs
  simp_rw [(he _).tsum_eq] at ht
  rw [←ht.tsum_eq]
  have hv (n:ℕ) : (∫t, f n t ∂AddCircle.haarAddCircle)=if k=n+l then c n else 0 := by
    simp only [f,integral_const_mul,phaseMon_orthogonal]
    split_ifs <;> simp
  simp_rw [hv]
  by_cases hl:l≤k
  · have eqv (n:ℕ):(k=n+l)↔n=k-l := by omega
    simp [eqv,hl,c]
  · have neq (n:ℕ):k≠n+l := by omega
    simp [neq,hl]
theorem circleHermiteCoeff (n:ℕ) (x y:ℂ) :
    (∫t:TorusOne,Complex.exp (y*phaseMon 1 t)*(x-phaseMon 1 t)^n*conj (phaseMon n t) ∂AddCircle.haarAddCircle) =
    ∑j∈range (n+1), (x^j*(-1:ℂ)^(n-j)*(n.choose j:ℂ))*(y^j/(j.factorial:ℂ)) := by
  classical
  let a (j:ℕ):ℂ:=x^j*(-1:ℂ)^(n-j)*(n.choose j:ℂ)
  let f (j:ℕ) (t:TorusOne):=a j*(Complex.exp (y*phaseMon 1 t)*phaseMon ((n-j:ℕ):ℤ) t*conj (phaseMon n t))
  have hp (t:TorusOne) : Complex.exp (y*phaseMon 1 t)*(x-phaseMon 1 t)^n*conj (phaseMon n t) =
      ∑j∈range (n+1),f j t := by
    rw [sub_eq_add_neg,add_pow,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [show -phaseMon 1 t=(-1)*phaseMon 1 t by ring,mul_pow,phaseMon_pow]
    dsimp only [f,a];ring
  simp_rw [hp]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl; intro j hj
    have hj':j≤n:=by simpa using hj
    simp [f,a,integral_const_mul,phaseExp_moment,Nat.sub_sub_self hj']
  · intro j _
    exact (continuous_const.mul ((((Complex.continuous_exp.comp (continuous_const.mul (phaseMon_cont 1))).mul (phaseMon_cont _))).mul (Complex.continuous_conj.comp (phaseMon_cont _)))).integrable_of_hasCompactSupport (.of_compactSpace _)
#print axioms circleHermiteCoeff
#print axioms phaseExp_moment
end
end Flandrin