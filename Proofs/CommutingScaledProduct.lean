module
public import CommutingAffineJets

@[expose] public section
namespace Flandrin
open Real Finset
noncomputable section
def lineTensor {d:ℕ}(g:ℝ→ℝ)(x v:Fin d→ℝ)(t:ℝ):ℝ:=∏i,g (x i+t*v i)
theorem tensor_line_bounds {d:ℕ}(g:ℝ→ℝ)(K:ℝ)(hg:Jet2Bound g K)(x v:Fin d→ℝ):
 let P:=lineTensor g x v
 let B:=(4*K)^d
 let V:=∑i,(v i)^2
 Differentiable ℝ P ∧ Differentiable ℝ (deriv P) ∧
 ∀t,|P t|≤B∧|deriv P t|≤B*sqrt V∧|deriv (deriv P) t|≤B*V:=by
 let V:=∑i,(v i)^2
 have hV:0≤V:=sum_nonneg fun _ _=>sq_nonneg _
 let m:=sqrt V
 have hm:0≤m:=sqrt_nonneg V
 have he:m^2=V:=sq_sqrt hV
 have hv(i):|v i|≤m:=by
  have h1:(v i)^2≤V:=single_le_sum (fun j (_:j∈univ)=>sq_nonneg (v j)) (mem_univ i)
  nlinarith only [h1,he,sq_abs (v i),hm,abs_nonneg (v i)]
 let u:Fin d→ℝ:=fun i=>v i/m
 have hu(i):|u i|≤1:=by
  by_cases hm0:m=0
  · simp [u,hm0]
  · have hp:0<m:=lt_of_le_of_ne hm (Ne.symm hm0)
    simpa only [u,abs_div,abs_of_nonneg hm] using (div_le_one hp).mpr (hv i)
 have hmu(i):m*u i=v i:=by
  by_cases h:m=0
  · have hz:v i=0:=abs_nonpos_iff.mp (by simpa [h] using hv i)
    simp [u,h,hz]
  · dsimp [u];field_simp
 let Q:=lineTensor g x u
 have hQ:Jet2Bound Q ((4*K)^d):=by
  change Jet2Bound (fun t=>∏i,g (x i+t*u i)) _
  simpa only [Finset.card_univ,Fintype.card_fin] using
   prod_jet2 (univ:Finset (Fin d)) (fun i t=>g (x i+t*u i)) K (fun i=>hg.comp_affine (x i) (u i) (hu i))
 have P:lineTensor g x v=(fun t=>Q (t*m)):=by
  funext t;unfold Q lineTensor;apply prod_congr rfl;intro i _;rw [mul_assoc,hmu]
 have hD(t:ℝ):HasDerivAt (fun t=>Q (t*m)) (deriv Q (t*m)*m) t:=by
  exact (hQ.diff (t*m)).hasDerivAt.comp t (by simpa using (hasDerivAt_id t).mul_const m : HasDerivAt (fun s:ℝ=>s*m) m t)
 have hDD(t:ℝ):HasDerivAt (fun t=>deriv Q (t*m)*m) ((deriv (deriv Q) (t*m)*m)*m) t:=by
  simpa using ((hQ.diff1 (t*m)).hasDerivAt.comp t ((hasDerivAt_id t).mul_const m)).mul_const m
 have h1:deriv (fun t=>Q (t*m))=(fun t=>deriv Q (t*m)*m):=funext fun t=>(hD t).deriv
 dsimp only
 rw [P,h1]
 refine ⟨fun t=>(hD t).differentiableAt,fun t=>(hDD t).differentiableAt,?_⟩
 intro t
 refine ⟨hQ.zer _,?_,?_⟩
 · rw [abs_mul,abs_of_nonneg hm];exact mul_le_mul_of_nonneg_right (hQ.one _) hm
 · rw [(hDD t).deriv,abs_mul,abs_mul,abs_of_nonneg hm,mul_assoc,←sq,he]
   exact mul_le_mul_of_nonneg_right (hQ.two _) hV
#print axioms tensor_line_bounds
end
end Flandrin