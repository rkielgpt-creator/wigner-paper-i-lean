module
public import FixedEulerWitnessDot
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic
@[expose] public section

namespace WignerPaperIFixedEuler
open Real Set Polynomial MeasureTheory Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 100000

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-! Actual fc:finite Euler derivative and the signed detector.
The finite coefficients p are nonnegative with sum one. Nodes
are precisely (1+s_i²)^−1, and no extra bound on their number or
separation is introduced. -/

def node (s t:ℝ):ℝ:=(1+t^2*s^2)⁻¹
def H (u:ℝ):ℝ:=u^2*(4*u-3)
def E (f:ℝ→ℝ):ℝ→ℝ:=fun t=>t*deriv f t
def G (p s:ι→ℝ):ℝ→ℝ:=fun t=>2*∑ i,p i*H (node (s i) t)
def F (j:Nat) (s t:ℝ):ℝ:=(node s t)^2*(q j).eval (node s t)
def S (j:Nat) (p u:ι→ℝ):ℝ:=2*∑ i,p i*(u i)^2*(q j).eval (u i)

theorem node_pos (s t:ℝ):0<node s t:=by
  unfold node
  positivity

theorem node_le_one (s t:ℝ):node s t≤1:=by
  unfold node
  apply inv_le_one_of_one_le₀
  nlinarith [sq_nonneg t,sq_nonneg s,mul_nonneg (sq_nonneg t) (sq_nonneg s)]

theorem node_hasDerivAt (s t:ℝ):
    HasDerivAt (node s) (-(2*t*s^2)/(1+t^2*s^2)^2) t:=by
  have h:HasDerivAt (fun x:ℝ=>1+x^2*s^2) (2*t*s^2) t:=by
    convert (hasDerivAt_const t (1:ℝ)).add (((hasDerivAt_id t).pow 2).mul_const (s^2)) using 1
    · funext x
      rfl
    · simp only [id_eq]
      ring
  exact h.inv (by positivity:1+t^2*s^2≠0)

theorem node_euler (s t:ℝ):
    t*(-(2*t*s^2)/(1+t^2*s^2)^2)= -2*node s t*(1-node s t):=by
  unfold node
  field_simp [show 1+t^2*s^2≠0 by positivity]
  ring

theorem F_zero (s t:ℝ):F 0 s t=H (node s t):=by
  simp [F,H,q_rec_zero]

theorem F_hasDerivAt (j:Nat) (s t:ℝ):
    HasDerivAt (F j s)
      (((2*node s t)*(q j).eval (node s t)+(node s t)^2*(q j).derivative.eval (node s t))*
        (-(2*t*s^2)/(1+t^2*s^2)^2)) t:=by
  have h:=node_hasDerivAt s t
  convert (h.pow 2).mul ((q j).hasDerivAt (node s t) |>.comp t h) using 1
  · funext x
    rfl
  · simp only [Function.comp_apply, Pi.pow_apply]
    ring

theorem F_euler (j:Nat) (s t:ℝ):t*deriv (F j s) t=F (j+1) s t:=by
  rw [(F_hasDerivAt j s t).deriv]
  calc
    _=((2*node s t)*(q j).eval (node s t)+(node s t)^2*(q j).derivative.eval (node s t))*
      (t*(-(2*t*s^2)/(1+t^2*s^2)^2)):=by ring
    _=F (j+1) s t:=by
      rw [node_euler,F,q_rec_succ,qStep_eval]
      ring

omit [DecidableEq ι] in
theorem E_iterate_actual (j:Nat) (p s:ι→ℝ):
    (E^[j]) (G p s)=fun t=>2*∑ i,p i*F j (s i) t:=by
  induction j with
  | zero=>
    funext t
    simp only [Function.iterate_zero_apply,G,F_zero]
  | succ j ih=>
    rw [Function.iterate_succ_apply',ih]
    funext t
    unfold E
    have hdiff:∀ i∈Finset.univ,
      DifferentiableAt ℝ (fun x=>p i*F j (s i) x) t:=
      fun i _=>((F_hasDerivAt j (s i) t).const_mul (p i)).differentiableAt
    have hsum: DifferentiableAt ℝ (fun x=>∑ i,p i*F j (s i) x) t:=
      DifferentiableAt.fun_sum hdiff
    rw [deriv_const_mul _ hsum,deriv_fun_sum hdiff]
    simp_rw [deriv_const_mul_field]
    calc
      _=2*(∑ i,p i*(t*deriv (F j (s i)) t)):=by
        rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _=_:=by simp_rw [F_euler]

omit [DecidableEq ι] in
theorem E_at_one (j:Nat) (p s:ι→ℝ):
    (E^[j]) (G p s) 1=S j p (fun i=>node (s i) 1):=by
  rw [E_iterate_actual,S]
  simp only [F, mul_assoc]

theorem log_two_lower: (1/2:ℝ)≤Real.log 2:=by
  have h:=Real.log_le_sub_one_of_pos (by norm_num:0<(1/2:ℝ))
  rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv] at h
  linarith

omit [DecidableEq ι] in
theorem node_at_one_bounds (s:ι→ℝ) (h:ℝ)
    (hs:∑ i,Real.log (1+(s i)^2)≤2*h):
    ∀ i,Real.exp (-2*h)≤node (s i) 1:=by
  intro i
  have hnonneg:∀ j:ι,0≤Real.log (1+(s j)^2):=fun j=>Real.log_nonneg (by nlinarith [sq_nonneg (s j)])
  have hi:(Real.log (1+(s i)^2))≤∑ j,Real.log (1+(s j)^2):=
    Finset.single_le_sum (fun j _=>hnonneg j) (Finset.mem_univ i)
  have hlog:Real.log (1+(s i)^2)≤2*h:=hi.trans hs
  have he:Real.exp (-2*h)≤Real.exp (-(Real.log (1+(s i)^2))):=
    Real.exp_le_exp.mpr (by linarith)
  simpa [node,Real.exp_neg,Real.exp_log (by positivity:0<1+(s i)^2)] using he

omit [DecidableEq ι] in
theorem smallNodes_count (s:ι→ℝ) (h:ℝ)
    (hs:∑ i,Real.log (1+(s i)^2)≤2*h):
    ((smallNodes (fun i=>node (s i) 1)).card:ℝ)≤4*h:=by
  let u:ι→ℝ:=fun i=>node (s i) 1
  have hn:∀ i:ι,0≤Real.log (1+(s i)^2):=fun i=>Real.log_nonneg (by nlinarith [sq_nonneg (s i)])
  have hsmall:∀ i∈smallNodes u,(1/2:ℝ)≤Real.log (1+(s i)^2):=by
    intro i hi
    have hu:(u i)<1/2:=(Finset.mem_filter.mp hi).2
    have he:(u i)=(1+(s i)^2)⁻¹:=by simp [u,node]
    rw [he] at hu
    have hden:0<(1+(s i)^2):=by positivity
    have hl:2≤1+(s i)^2:=by
      have hm:1<(1/2)*(1+(s i)^2):=(inv_lt_iff_one_lt_mul₀ hden).mp hu
      linarith
    exact log_two_lower.trans (Real.log_le_log (by norm_num) hl)
  have hsum:(1/2)*((smallNodes u).card:ℝ)≤
      ∑ i∈smallNodes u,Real.log (1+(s i)^2):=by
    simpa [mul_comm] using Finset.sum_le_sum (f:=fun _=>(1/2:ℝ)) (g:=fun i=>Real.log (1+(s i)^2)) hsmall
  have hsub:(∑ i∈smallNodes u,Real.log (1+(s i)^2))≤∑ i,Real.log (1+(s i)^2):=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _=>hn i)
  linarith

def Bbound (l:Nat):ℝ:=2^l+1
def Qbound (l:Nat):ℝ:=4*(4*((l:ℝ)+4))^l
def GammaBound (l:Nat):ℝ:=Bbound l*(1+Qbound l)^l

theorem Bbound_pos (l:Nat):0<Bbound l:=by unfold Bbound;positivity
theorem Qbound_nonneg (l:Nat):0≤Qbound l:=by unfold Qbound;positivity
theorem GammaBound_nonneg (l:Nat):0≤GammaBound l:=by
  unfold GammaBound
  exact mul_nonneg (Bbound_pos l).le (pow_nonneg (by linarith [Qbound_nonneg l]) l)

theorem q_at_most_Q (l:Nat) (j:Nat) (hj:j<l):coeffBound (q j) (Qbound l):=by
  apply coeffBound_mono (q_coeffBound l j hj.le)
  unfold Qbound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_right₀ (by linarith [show 0≤(l:ℝ) by positivity]) hj.le

theorem centered_witness_expansion (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1):
    let l:=witnessDegree (smallNodes u)
    ∃ γ:Nat→ℝ,
      witness u-C (mean (witness u))=∑ j∈Finset.range l,C (γ j)*q j ∧
      ∀ j<l,|γ j|≤GammaBound l:=by
  dsimp only
  let l:=witnessDegree (smallNodes u)
  let b:=mean (witness u)
  have hB:=Bbound_pos l
  have hQ:=Qbound_nonneg l
  have hc:coeffBound (C b:P) 1:=by
    intro n
    rw [coeff_C]
    split_ifs
    · simpa using mean_witness_abs_le_one u hu
    · norm_num
  have hp:=coeffBound_sub (witness_coeffBound u hu) hc
  have hd:(witness u-C b).natDegree≤l:=by
    apply natDegree_le_of_coeff_zero
    intro n hn
    rw [coeff_sub,coeff_eq_zero_of_natDegree_lt ((witness_degree_le u).trans_lt hn),
      coeff_C_of_ne_zero (by omega),sub_zero]
  have hz:mean (witness u-C b)=0:=by
    rw [mean_sub,mean_C]
    change mean (witness u)-mean (witness u)=0
    exact sub_self _
  exact mean_centered_elimination l (Bbound l) (Qbound l) hB.le hQ
    _ hd hp (q_at_most_Q l) hz

/-- Signed detector. The corrected sign is explicitly ≤−b e^(−4h)
for the half sum; the theorem below uses full sum and absolute
value. This is precisely the paper's Euler coefficient test. -/
theorem witness_signed_detector (p u:ι→ℝ) (h:ℝ)
    (hp:∀ i,0≤p i) (hnorm:∑ i,p i=1)
    (hu:∀ i,u i∈Icc (0:ℝ) 1) (hulo:∀ i,Real.exp (-2*h)≤u i):
    let l:=witnessDegree (smallNodes u)
    ∃ γ:Nat→ℝ,
      (∀ j<l,|γ j|≤GammaBound l) ∧
      2*mean (witness u)*Real.exp (-4*h)≤
        |∑ j∈Finset.range l,γ j*S j p u|:=by
  dsimp only
  let l:=witnessDegree (smallNodes u)
  let b:=mean (witness u)
  obtain ⟨γ,he,hγ⟩:=centered_witness_expansion u hu
  have hb:0<b:=(Real.exp_pos _).trans_le (witness_mean_lower u hu)
  have hsum: (∑ j∈Finset.range l,γ j*S j p u)=
      2*∑ i,p i*(u i)^2*((witness u).eval (u i)-b):=by
    unfold S
    have heval (i:ι): (∑ j∈Finset.range l,γ j*(q j).eval (u i))=
        (witness u).eval (u i)-b:=by
      have h:=congrArg (Polynomial.eval (u i)) he
      simpa [Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_finsetSum,
        Polynomial.eval_mul,b] using h.symm
    calc
      _=2*∑ i,p i*(u i)^2*(∑ j∈Finset.range l,γ j*(q j).eval (u i)):=by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _=_:=by simp_rw [heval]
  have hsquare (i:ι): Real.exp (-4*h)≤(u i)^2:=by
    have he:Real.exp (-4*h)=(Real.exp (-2*h))^2:=by
      rw [show -4*h=(-2*h)+(-2*h) by ring,Real.exp_add,pow_two]
    rw [he]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (hulo i) _
  have hterm (i:ι):p i*(u i)^2*((witness u).eval (u i)-b)≤
      -(p i*b*Real.exp (-4*h)):=by
    have hW:=witness_node_nonpos u hu i
    have hpos:0≤p i*(u i)^2:=mul_nonneg (hp i) (sq_nonneg _)
    calc
      _≤p i*(u i)^2*(-b):=mul_le_mul_of_nonneg_left (by linarith) hpos
      _= -(p i*b*(u i)^2):=by ring
      _≤_:=neg_le_neg (mul_le_mul_of_nonneg_left (hsquare i) (mul_nonneg (hp i) hb.le))
  have hz:(∑ j∈Finset.range l,γ j*S j p u)≤ -(2*b*Real.exp (-4*h)):=by
    rw [hsum,show -(2*b*Real.exp (-4*h))=2*(-(b*Real.exp (-4*h))) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _≤∑ i,-(p i*b*Real.exp (-4*h)):=Finset.sum_le_sum fun i _=>hterm i
      _=-(b*Real.exp (-4*h)):=by
        rw [Finset.sum_neg_distrib,←Finset.sum_mul,←Finset.sum_mul,hnorm,one_mul]
  refine ⟨γ,hγ,?_⟩
  exact (by linarith:2*b*Real.exp (-4*h)≤ -(∑ j∈Finset.range l,γ j*S j p u)).trans
    (neg_le_abs _)

#print axioms node_hasDerivAt
#print axioms F_euler
#print axioms E_iterate_actual
#print axioms E_at_one
#print axioms node_at_one_bounds
#print axioms smallNodes_count
#print axioms centered_witness_expansion
#print axioms witness_signed_detector
end
end WignerPaperIFixedEuler
