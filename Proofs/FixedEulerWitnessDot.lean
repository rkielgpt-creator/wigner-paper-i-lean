module
public import FixedEulerJensenDot
public import Mathlib.Tactic
@[expose] public section

namespace WignerPaperIFixedEuler
open Real Set Polynomial MeasureTheory intervalIntegral Finset
open scoped Interval
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-! The exact separating witness W of fc:finite:
(1/2−u)(1−u)^M ∏_{small nodes}(u−u_i)^2.
All constants here are explicit but intentionally generous. They
imply the manuscript's absolute-constant order without altering
the witness, sign or Jensen argument. -/

def smallNodes (u:ι→ℝ):Finset ι:=Finset.univ.filter fun i=>u i<1/2
def witnessPower (s:Finset ι):Nat:=128*(s.card+1)
def witnessDegree (s:Finset ι):Nat:=2*s.card+witnessPower s+1
def witness (u:ι→ℝ):P:=
  let s:=smallNodes u
  (C (1/2)-X)*(1-X)^witnessPower s*∏ i∈s,(X-C (u i))^2

omit [DecidableEq ι] in
theorem witness_eval (u:ι→ℝ) (x:ℝ):
    (witness u).eval x=(1/2-x)*(1-x)^witnessPower (smallNodes u)*
      squareProduct (smallNodes u) u x:=by
  simp [witness,squareProduct,Polynomial.eval_prod]

omit [Fintype ι] [DecidableEq ι] in
theorem squareProduct_nonneg (s:Finset ι) (u:ι→ℝ) (x:ℝ):
    0≤squareProduct s u x:=by
  unfold squareProduct
  exact Finset.prod_nonneg fun i _=>sq_nonneg _

omit [Fintype ι] in
theorem squareProduct_le_one (s:Finset ι) (u:ι→ℝ) (x:ℝ)
    (hu:∀ i∈s,u i∈Icc (0:ℝ) 1) (hx:x∈Icc (0:ℝ) 1):
    squareProduct s u x≤1:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [squareProduct]
  | insert i s hi ih=>
    have hi':u i∈Icc (0:ℝ) 1:=hu i (mem_insert_self _ _)
    have hab:|x-u i|≤1:=abs_le.2 ⟨by linarith [hx.1,hi'.2],by linarith [hx.2,hi'.1]⟩
    have hplus:0≤1+(x-u i):=by linarith [(abs_le.mp hab).1]
    have hsq:(x-u i)^2≤1:=by
      nlinarith [mul_nonneg (sub_nonneg.mpr (abs_le.mp hab).2) hplus]
    have hs:=ih (fun j hj=>hu j (mem_insert_of_mem hj))
    rw [squareProduct,Finset.prod_insert hi]
    exact (mul_le_mul hsq hs (squareProduct_nonneg s u x) zero_le_one).trans_eq (one_mul 1)

omit [DecidableEq ι] in
theorem smallNodes_unit (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1):
    ∀ i∈smallNodes u,u i∈Icc (0:ℝ) (1/2):=by
  intro i hi
  exact ⟨(hu i).1,(Finset.mem_filter.mp hi).2.le⟩

omit [DecidableEq ι] in
theorem witness_node_nonpos (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1) (i:ι):
    (witness u).eval (u i)≤0:=by
  rw [witness_eval]
  by_cases hi:u i<1/2
  · have him:i∈smallNodes u:=Finset.mem_filter.mpr ⟨mem_univ _,hi⟩
    have hz:squareProduct (smallNodes u) u (u i)=0:=by
      unfold squareProduct
      exact Finset.prod_eq_zero him (by simp)
    rw [hz,mul_zero]
  · have h0:0≤(1-u i)^witnessPower (smallNodes u):=pow_nonneg (sub_nonneg.mpr (hu i).2) _
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hi)) h0)
      (squareProduct_nonneg _ _ _)

omit [DecidableEq ι] in
theorem witness_eval_nonneg (u:ι→ℝ) {x:ℝ} (hx:x∈Icc (0:ℝ) (1/2)):
    0≤(witness u).eval x:=by
  rw [witness_eval]
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2)
    (pow_nonneg (by linarith [hx.2]) _)) (squareProduct_nonneg _ _ _)

theorem witness_eval_abs_le_one (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1)
    {x:ℝ} (hx:x∈Icc (0:ℝ) 1):
    |(witness u).eval x|≤1:=by
  rw [witness_eval,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _),
    abs_of_nonneg (squareProduct_nonneg _ _ _)]
  have h1:|1/2-x|≤1:=abs_le.2 ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have h2:(1-x)^witnessPower (smallNodes u)≤1:=
    pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1])
  have h3:=squareProduct_le_one (smallNodes u) u x (fun i _=>hu i) hx
  have h12:|1/2-x| * (1-x)^witnessPower (smallNodes u)≤1:=by
    simpa using mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr hx.2) _) zero_le_one
  simpa using mul_le_mul h12 h3 (squareProduct_nonneg _ _ _) zero_le_one

theorem mean_witness_abs_le_one (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1):
    |mean (witness u)|≤1:=by
  apply abs_le.2
  have hi:=mean_integrable (witness u)
  have hneg:=weight_integrable.const_mul (-1)
  have hlo: (∫ x in (0:ℝ)..1,-1*weight x)≤mean (witness u):=
    intervalIntegral.integral_mono_on zero_le_one hneg hi (fun x hx=>by
      have hh:-(1:ℝ)≤(witness u).eval x:=(abs_le.mp (witness_eval_abs_le_one u hu hx)).1
      rw [mul_comm (-1:ℝ) (weight x)]
      exact mul_le_mul_of_nonneg_left hh (weight_nonneg x hx.1 hx.2))
  have hhi:mean (witness u)≤(∫ x in (0:ℝ)..1,weight x):=
    intervalIntegral.integral_mono_on zero_le_one hi weight_integrable (fun x hx=>by
      have hh:(witness u).eval x≤1:=(abs_le.mp (witness_eval_abs_le_one u hu hx)).2
      simpa using mul_le_mul_of_nonneg_left hh (weight_nonneg x hx.1 hx.2))
  rw [intervalIntegral.integral_const_mul,weight_integral,mul_one] at hlo
  rw [weight_integral] at hhi
  exact ⟨hlo,hhi⟩

omit [DecidableEq ι] in
theorem witness_degree_le (u:ι→ℝ):
    (witness u).natDegree≤witnessDegree (smallNodes u):=by
  have ha:((C (1/2)-X):P).natDegree=1:=by
    rw [show (C (1/2)-X:P)= -(X-C (1/2)) by ring,
      natDegree_neg,natDegree_X_sub_C]
  have hb:((1-X):P).natDegree=1:=by
    rw [show (1-X:P)= -(X-C 1) by simp,natDegree_neg,natDegree_X_sub_C]
  have hprod:(∏ i∈smallNodes u,(X-C (u i):P)^2).natDegree≤2*(smallNodes u).card:=by
    calc
      _≤∑ i∈smallNodes u,((X-C (u i):P)^2).natDegree:=natDegree_prod_le (smallNodes u) (fun i=>(X-C (u i):P)^2)
      _≤∑ i∈smallNodes u,2:=
        Finset.sum_le_sum (fun i _=>by simp)
      _=_:=by simp [mul_comm]
  have hpow:((1-X:P)^witnessPower (smallNodes u)).natDegree≤witnessPower (smallNodes u):=by
    simp [hb]
  unfold witness witnessDegree
  dsimp only
  exact natDegree_mul_le.trans (by
    have hh:=natDegree_mul_le (p:=((C (1/2)-X):P))
      (q:=(1-X)^witnessPower (smallNodes u))
    omega)

theorem coeffBound_witness_linear:
    coeffBound ((C (1/2)-X):P) 1:=by
  intro n
  cases n with
  | zero=>norm_num [coeff_sub]
  | succ n=>cases n <;> simp [coeff_X]

theorem coeffBound_oneMinus_pow {p:P} {B:ℝ} (h:coeffBound p B) (hB:0≤B) (M:Nat):
    coeffBound (p*(1-X)^M) (B*2^M):=by
  induction M with
  | zero=>simpa using h
  | succ M ih=>
    have h' :=coeffBound_neg (coeffBound_mul_linear (v:=1) ih
      (by positivity) (by norm_num))
    have he:p*(1-X)^(M+1)= -((p*(1-X)^M)*(X-C 1)):=by
      rw [pow_succ]
      simp
      ring
    rw [he]
    convert h' using 1
    rw [pow_succ]
    ring

omit [Fintype ι] in
theorem coeffBound_squareFactors (s:Finset ι) (u:ι→ℝ)
    (hu:∀ i∈s,|u i|≤1) {p:P} {B:ℝ} (hp:coeffBound p B) (hB:0≤B):
    coeffBound (p*∏ i∈s,(X-C (u i))^2) (B*4^s.card):=by
  classical
  induction s using Finset.induction_on generalizing p B with
  | empty=>simpa using hp
  | insert i s hi ih=>
    have h1:=coeffBound_mul_linear hp hB (hu i (mem_insert_self _ _))
    have h2:=coeffBound_mul_linear h1 (by positivity) (hu i (mem_insert_self _ _))
    have h3:=ih (fun j hj=>hu j (mem_insert_of_mem hj)) h2 (by positivity)
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    convert h3 using 1 <;> ring

theorem witness_coeffBound (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1):
    coeffBound (witness u) (2^witnessDegree (smallNodes u):ℝ):=by
  have h:=coeffBound_oneMinus_pow coeffBound_witness_linear zero_le_one (witnessPower (smallNodes u))
  have h2:=coeffBound_squareFactors (smallNodes u) u (fun i _=>abs_le.2
    ⟨by linarith [(hu i).1],(hu i).2⟩) h (by positivity)
  apply coeffBound_mono h2
  have he:(2:ℝ)^witnessDegree (smallNodes u)=
      (2:ℝ)^witnessPower (smallNodes u)*4^(smallNodes u).card*2:=by
    unfold witnessDegree
    rw [pow_add,pow_add,pow_mul]
    norm_num
    ring
  rw [he,one_mul]
  nlinarith [show 0≤(2:ℝ)^witnessPower (smallNodes u)*4^(smallNodes u).card by positivity]

theorem weight_lower_fixed_interval {x:ℝ} (hx:x∈Icc intervalA intervalB):
    (1/8:ℝ)≤weight x:=by
  have hxlo:(1/8:ℝ)≤x:=hx.1
  have hxhi:x≤1/4:=hx.2
  have hs:1/4≤Real.sqrt x:=by
    rw [←Real.sqrt_sq (by norm_num: (0:ℝ)≤1/4)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have ht:0<Real.sqrt (1-x):=Real.sqrt_pos.2 (by linarith)
  have ht1:Real.sqrt (1-x)≤1:=by
    calc
      _≤Real.sqrt 1:=Real.sqrt_le_sqrt (by linarith)
      _=1:=Real.sqrt_one
  have hc:(1/2:ℝ)≤2/Real.pi:=by
    apply (le_div_iff₀ Real.pi_pos).2
    linarith [Real.pi_le_four]
  have hq:1/4≤Real.sqrt x/Real.sqrt (1-x):=by
    apply (le_div_iff₀ ht).2
    linarith
  rw [weight,rawWeight_eq _ (by linarith) (by linarith)]
  nlinarith [mul_le_mul hc hq (by norm_num: (0:ℝ)≤1/4)
    (by positivity:0≤2/Real.pi)]

omit [DecidableEq ι] in
theorem witness_positive_box (u:ι→ℝ) {x:ℝ} (hx:x∈Icc intervalA intervalB):
    (1/32)*(3/4:ℝ)^witnessPower (smallNodes u)*squareProduct (smallNodes u) u x≤
      weight x*(witness u).eval x:=by
  have ha:(1/8:ℝ)≤x:=hx.1
  have hb:x≤(1/4:ℝ):=hx.2
  have h1:1/4≤(1/2:ℝ)-x:=by linarith
  have hp:(3/4:ℝ)^witnessPower (smallNodes u)≤(1-x)^witnessPower (smallNodes u):=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hw:=weight_lower_fixed_interval hx
  have hq:=squareProduct_nonneg (smallNodes u) u x
  have h12: (1/4)*(3/4:ℝ)^witnessPower (smallNodes u)≤
    (1/2-x)*(1-x)^witnessPower (smallNodes u):=
    mul_le_mul h1 hp (by positivity) (by linarith)
  have h13:=mul_le_mul hw h12 (by positivity:0≤(1/4)*(3/4:ℝ)^witnessPower (smallNodes u))
    (by linarith:0≤weight x)
  rw [witness_eval]
  calc
    _=(1/8*((1/4)*(3/4:ℝ)^witnessPower (smallNodes u)))*squareProduct (smallNodes u) u x:=by ring
    _≤(weight x*((1/2-x)*(1-x)^witnessPower (smallNodes u)))*squareProduct (smallNodes u) u x:=
      mul_le_mul_of_nonneg_right h13 hq
    _=_:=by ring

theorem witness_negative_tail (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1)
    {x:ℝ} (hx:x∈Icc (1/2:ℝ) 1):
    -((1/2:ℝ)^witnessPower (smallNodes u))*weight x≤weight x*(witness u).eval x:=by
  have hx':x∈Icc (0:ℝ) 1:=⟨by linarith [hx.1],hx.2⟩
  have hp:(1-x)^witnessPower (smallNodes u)≤(1/2:ℝ)^witnessPower (smallNodes u):=
    pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1]) _
  have hq:=squareProduct_le_one (smallNodes u) u x (fun i _=>hu i) hx'
  have hqn:=squareProduct_nonneg (smallNodes u) u x
  have ha:0≤x-1/2:=sub_nonneg.mpr hx.1
  have ha1:x-1/2≤1:=by linarith [hx.2]
  have hA:(x-1/2)*(1-x)^witnessPower (smallNodes u)≤(1/2:ℝ)^witnessPower (smallNodes u):=by
    simpa using mul_le_mul ha1 hp (pow_nonneg (sub_nonneg.mpr hx.2) _) zero_le_one
  have hB:(x-1/2)*(1-x)^witnessPower (smallNodes u)*squareProduct (smallNodes u) u x≤
      (1/2:ℝ)^witnessPower (smallNodes u):=by
    simpa using mul_le_mul hA hq hqn (by positivity:0≤(1/2:ℝ)^witnessPower (smallNodes u))
  have hW:-((1/2:ℝ)^witnessPower (smallNodes u))≤(witness u).eval x:=by
    rw [witness_eval]
    nlinarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hW (weight_nonneg x hx'.1 hx'.2)

theorem integrable_subinterval {f:ℝ→ℝ}
    (hf:IntervalIntegrable f volume 0 1) {a b:ℝ}
    (ha:a∈Icc (0:ℝ) 1) (hb:b∈Icc (0:ℝ) 1):
    IntervalIntegrable f volume a b:=by
  apply hf.mono_set
  rw [Set.uIcc_of_le zero_le_one]
  exact Set.uIcc_subset_Icc ha hb

theorem witness_mean_raw_lower (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1):
    (1/256)*(3/4:ℝ)^witnessPower (smallNodes u)*Real.exp (-32*((smallNodes u).card:ℝ))-
      (1/2:ℝ)^witnessPower (smallNodes u)≤mean (witness u):=by
  let f:ℝ→ℝ:=fun x=>weight x*(witness u).eval x
  let M:=witnessPower (smallNodes u)
  have hf:IntervalIntegrable f volume 0 1:=mean_integrable _
  have hi0:IntervalIntegrable f volume 0 intervalA:=integrable_subinterval hf
    (by norm_num) (by norm_num [intervalA])
  have hi1:IntervalIntegrable f volume intervalA intervalB:=integrable_subinterval hf
    (by norm_num [intervalA]) (by norm_num [intervalB])
  have hi2:IntervalIntegrable f volume intervalB (1/2):=integrable_subinterval hf
    (by norm_num [intervalB]) (by norm_num)
  have hi3:IntervalIntegrable f volume (1/2) 1:=integrable_subinterval hf
    (by norm_num) (by norm_num)
  have h0:0≤∫ x in (0:ℝ)..intervalA,f x:=by
    apply intervalIntegral.integral_nonneg (by norm_num [intervalA])
    intro x hx
    have hA:intervalA≤(1:ℝ):=by norm_num [intervalA]
    exact mul_nonneg (weight_nonneg x hx.1 (hx.2.trans hA))
      (witness_eval_nonneg u ⟨hx.1,hx.2.trans (by norm_num [intervalA])⟩)
  have h2:0≤∫ x in intervalB..(1/2:ℝ),f x:=by
    apply intervalIntegral.integral_nonneg (by norm_num [intervalB])
    intro x hx
    have ha:0≤x:=(by norm_num [intervalB]: (0:ℝ)≤ intervalB).trans hx.1
    exact mul_nonneg (weight_nonneg x ha (by linarith [hx.2]))
      (witness_eval_nonneg u ⟨ha,hx.2⟩)
  have hp:IntervalIntegrable (fun x=>(1/32)*(3/4:ℝ)^M*squareProduct (smallNodes u) u x)
    volume intervalA intervalB:=((squareProduct_continuous _ _).intervalIntegrable _ _).const_mul _
  have h1:=intervalIntegral.integral_mono_on (by norm_num [intervalA,intervalB]) hp hi1
    (fun x hx=>witness_positive_box u hx)
  rw [intervalIntegral.integral_const_mul] at h1
  have hJ:=squareProduct_integral_lower (smallNodes u) u (smallNodes_unit u hu)
  have h1':(1/256)*(3/4:ℝ)^M*Real.exp (-32*((smallNodes u).card:ℝ))≤
      ∫ x in intervalA..intervalB,f x:=by
    calc
      _=(1/32)*(3/4:ℝ)^M*((1/8)*Real.exp (-32*((smallNodes u).card:ℝ))):=by ring
      _≤(1/32)*(3/4:ℝ)^M*∫ x in intervalA..intervalB,squareProduct (smallNodes u) u x:=
        mul_le_mul_of_nonneg_left hJ (by positivity)
      _≤_:=h1
  have hw3:IntervalIntegrable weight volume (1/2) 1:=integrable_subinterval weight_integrable
    (by norm_num) (by norm_num)
  have hw0:IntervalIntegrable weight volume 0 (1/2):=integrable_subinterval weight_integrable
    (by norm_num) (by norm_num)
  have hw0pos:0≤∫ x in (0:ℝ)..(1/2:ℝ),weight x:=
    intervalIntegral.integral_nonneg (by norm_num) (fun x hx=>weight_nonneg x hx.1 (by linarith [hx.2]))
  have hws:=intervalIntegral.integral_add_adjacent_intervals hw0 hw3
  rw [weight_integral] at hws
  have hwle:(∫ x in (1/2:ℝ)..1,weight x)≤1:=by linarith
  have h3:=intervalIntegral.integral_mono_on (by norm_num:(1/2:ℝ)≤1)
    (hw3.const_mul (-((1/2:ℝ)^M))) hi3 (fun x hx=>witness_negative_tail u hu hx)
  rw [intervalIntegral.integral_const_mul] at h3
  have h3':-((1/2:ℝ)^M)≤∫ x in (1/2:ℝ)..1,f x:=by
    have hneg:-((1/2:ℝ)^M)≤0:=neg_nonpos.mpr (pow_nonneg (by norm_num) M)
    have hz:=mul_le_mul_of_nonpos_left hwle hneg
    rw [mul_one] at hz
    exact hz.trans h3
  have hone:=intervalIntegral.integral_add_adjacent_intervals hi0 hi1
  have htwo:=intervalIntegral.integral_add_adjacent_intervals (hi0.trans hi1) hi2
  have hthree:=intervalIntegral.integral_add_adjacent_intervals (hi0.trans (hi1.trans hi2)) hi3
  change _≤∫ x in (0:ℝ)..1,f x
  linarith

theorem pow_eq_exp_nat_log {x:ℝ} (hx:0<x) (n:Nat):
    x^n=Real.exp ((n:ℝ)*Real.log x):=by
  rw [←Real.log_pow,Real.exp_log (pow_pos hx _)]

theorem exp_neg_nine_le_recip512:Real.exp (-9)≤1/512:=by
  have hlog:Real.log ((1:ℝ)/512)= -9*Real.log 2:=by
    rw [show ((1:ℝ)/512)=((2:ℝ)^9)⁻¹ by norm_num,Real.log_inv,Real.log_pow]
    norm_num
  have h2:Real.log 2≤1:=by
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
  rw [←Real.exp_log (by norm_num:0<(1/512:ℝ))]
  exact Real.exp_le_exp.mpr (by linarith)

theorem witness_tail_absorb (L:Nat) (M:Nat) (hM:M=128*(L+1)):
    (1/2:ℝ)^M≤(1/512)*(3/4:ℝ)^M*Real.exp (-32*(L:ℝ)):=by
  have hlog:Real.log (2/3:ℝ)≤-1/3:=by
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2/3)]
  have hMn:(M:ℝ)=128*((L:ℝ)+1):=by exact_mod_cast hM
  have hr:(2/3:ℝ)^M≤Real.exp (-9-32*(L:ℝ)):=by
    rw [pow_eq_exp_nat_log (by norm_num)]
    apply Real.exp_le_exp.mpr
    have hm:=mul_le_mul_of_nonneg_left hlog (by positivity:0≤(M:ℝ))
    linarith
  have hratio:(1/2:ℝ)^M=(2/3:ℝ)^M*(3/4:ℝ)^M:=by rw [←mul_pow];norm_num
  rw [hratio]
  calc
    _≤Real.exp (-9-32*(L:ℝ))*(3/4:ℝ)^M:=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _=Real.exp (-9)*(3/4:ℝ)^M*Real.exp (-32*(L:ℝ)):=by rw [sub_eq_add_neg,Real.exp_add];ring
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right exp_neg_nine_le_recip512 (by positivity)) (by positivity)

theorem witness_mean_lower (u:ι→ℝ) (hu:∀ i,u i∈Icc (0:ℝ) 1):
    Real.exp (-200*(((smallNodes u).card+1:Nat):ℝ))≤mean (witness u):=by
  let L:Nat:=(smallNodes u).card
  let M:=witnessPower (smallNodes u)
  have hM:M=128*(L+1):=rfl
  have ha:=witness_tail_absorb L M hM
  have hb:=witness_mean_raw_lower u hu
  have hc:(1/512)*(3/4:ℝ)^M*Real.exp (-32*(L:ℝ))≤mean (witness u):=by
    linarith
  have hlog: -1≤Real.log (3/4:ℝ):=by
    rw [show (3/4:ℝ)=(4/3:ℝ)⁻¹ by norm_num,Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4/3)]
  have hp:Real.exp (-(M:ℝ))≤(3/4:ℝ)^M:=by
    rw [pow_eq_exp_nat_log (by norm_num)]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hlog (by positivity:0≤(M:ℝ))])
  have hpre:Real.exp (-9)*Real.exp (-(M:ℝ))*Real.exp (-32*(L:ℝ))≤
    (1/512)*(3/4:ℝ)^M*Real.exp (-32*(L:ℝ)):=
    mul_le_mul_of_nonneg_right
      (mul_le_mul exp_neg_nine_le_recip512 hp (by positivity) (by norm_num)) (by positivity)
  have hMn:(M:ℝ)=128*((L:ℝ)+1):=by exact_mod_cast hM
  refine (Real.exp_le_exp.mpr
    (show (-200:ℝ)*((L+1:Nat):ℝ)≤-9+(-(M:ℝ))+(-32*(L:ℝ)) by
      rw [Nat.cast_succ,hMn]; linarith [show 0≤(L:ℝ) by positivity])).trans ?_
  rw [Real.exp_add,Real.exp_add]
  exact hpre.trans hc

#print axioms witness_eval
#print axioms witness_node_nonpos
#print axioms mean_witness_abs_le_one
#print axioms witness_degree_le
#print axioms witness_coeffBound
#print axioms weight_lower_fixed_interval
#print axioms witness_positive_box
#print axioms witness_negative_tail
#print axioms witness_mean_raw_lower
#print axioms witness_mean_lower
end
end WignerPaperIFixedEuler
