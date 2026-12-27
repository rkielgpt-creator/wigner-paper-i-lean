module
public import FixedEulerMeanDot
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
@[expose] public section

namespace WignerPaperIFixedEuler
open Real Set MeasureTheory intervalIntegral Finset
open scoped Interval MeasureTheory ENNReal
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

/-! Actual Jensen lower bound from the manuscript. The fixed
interval has length 1/8 and all roots lie in [0,1/2]. Integrability
of the logarithm includes its singularity at each root; equality
of exp of the log sum with the polynomial product is a.e., not a
false pointwise equality at a root (Lean log 0 is totalized). -/

def intervalA:ℝ:=1/8
def intervalB:ℝ:=1/4

theorem log_nonpos_unit {x:ℝ} (hx:x∈Icc (-1:ℝ) 1):log x≤0:=by
  rw [←Real.log_abs]
  exact Real.log_nonpos (abs_nonneg _) (abs_le.2 hx)

theorem shiftedLog_integrable (v:ℝ):
    IntervalIntegrable (fun x:ℝ=>Real.log (x-v)) volume intervalA intervalB:=by
  have h:IntervalIntegrable Real.log volume (intervalA-v) (intervalB-v):=
    intervalIntegral.intervalIntegrable_log'
  simpa using h.comp_sub_right v

/-- Integral of log |x-v| on the fixed interval is at least −2,
uniformly over all possible small nodes. This is the exact
integrability argument used before Jensen in the written proof. -/
theorem shiftedLog_lower {v:ℝ} (hv:v∈Icc (0:ℝ) (1/2)):
    -2≤ ∫ x in intervalA..intervalB,Real.log (x-v):=by
  have hal:-1≤ intervalA-v:=by unfold intervalA;linarith [hv.2]
  have hab:intervalA-v≤ intervalB-v:=by unfold intervalA intervalB;linarith
  have hbu:intervalB-v≤1:=by unfold intervalB;linarith [hv.1]
  rw [intervalIntegral.integral_comp_sub_right]
  have ha:IntervalIntegrable Real.log volume (-1) (intervalA-v):=
    intervalIntegral.intervalIntegrable_log'
  have hb:IntervalIntegrable Real.log volume (intervalA-v) (intervalB-v):=
    intervalIntegral.intervalIntegrable_log'
  have hc:IntervalIntegrable Real.log volume (intervalB-v) 1:=
    intervalIntegral.intervalIntegrable_log'
  have h1:(∫ x in (-1:ℝ)..intervalA-v,Real.log x)≤0:=by
    have hf:=intervalIntegral.integral_mono_on hal ha intervalIntegrable_const
      (fun x hx=>log_nonpos_unit ⟨hx.1,hx.2.trans (hab.trans hbu)⟩)
    simpa using hf
  have h2:(∫ x in intervalB-v..(1:ℝ),Real.log x)≤0:=by
    have hf:=intervalIntegral.integral_mono_on hbu hc intervalIntegrable_const
      (fun x hx=>log_nonpos_unit ⟨hal.trans (hab.trans hx.1),hx.2⟩)
    simpa using hf
  have h3:(∫ x in (-1:ℝ)..(1:ℝ),Real.log x)= -2:=by
    rw [_root_.integral_log]
    norm_num [Real.log_neg_eq_log]
  have hsum:=intervalIntegral.integral_add_adjacent_intervals ha hb
  have hsum':=(intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc)
  rw [←hsum, h3] at hsum'
  linarith

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def logProduct (s:Finset ι) (u:ι→ℝ) (x:ℝ):ℝ:=
  2*∑ i∈s,Real.log (x-u i)
def squareProduct (s:Finset ι) (u:ι→ℝ) (x:ℝ):ℝ:=
  ∏ i∈s,(x-u i)^2

omit [Fintype ι] [DecidableEq ι] in
theorem logProduct_integrable (s:Finset ι) (u:ι→ℝ):
    IntervalIntegrable (logProduct s u) volume intervalA intervalB:=by
  have h:=IntervalIntegrable.sum s (fun i _=>shiftedLog_integrable (u i))
  change IntervalIntegrable (fun x:ℝ=>2*∑ i∈s,Real.log (x-u i)) volume intervalA intervalB
  simpa only [Finset.sum_apply] using h.const_mul 2

omit [Fintype ι] [DecidableEq ι] in
theorem squareProduct_continuous (s:Finset ι) (u:ι→ℝ):Continuous (squareProduct s u):=by
  unfold squareProduct
  fun_prop

omit [Fintype ι] in
theorem logProduct_integral_lower (s:Finset ι) (u:ι→ℝ)
    (hu:∀ i∈s,u i∈Icc (0:ℝ) (1/2)):
    -4*(s.card:ℝ)≤ ∫ x in intervalA..intervalB,logProduct s u x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [logProduct]
  | insert i s hi ih=>
    have hi' :=shiftedLog_lower (hu i (mem_insert_self _ _))
    have hs:=ih (fun j hj=>hu j (mem_insert_of_mem hj))
    have he:(fun x=>logProduct (insert i s) u x)=
        (fun x=>2*Real.log (x-u i)+logProduct s u x):=by
      funext x
      simp [logProduct,Finset.sum_insert hi]
      ring
    rw [he,intervalIntegral.integral_add ((shiftedLog_integrable (u i)).const_mul 2)
      (logProduct_integrable s u),intervalIntegral.integral_const_mul,Finset.card_insert_of_notMem hi,
      Nat.cast_succ]
    linarith

omit [Fintype ι] in
theorem exp_logProduct_eq (s:Finset ι) (u:ι→ℝ) (x:ℝ)
    (hx:∀ i∈s,x≠u i):
    Real.exp (logProduct s u x)=squareProduct s u x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [logProduct,squareProduct]
  | insert i s hi ih=>
    have hne: x-u i≠0:=sub_ne_zero.mpr (hx i (mem_insert_self _ _))
    have hsq:Real.exp (2*Real.log (x-u i))=(x-u i)^2:=by
      rw [two_mul,Real.exp_add,Real.exp_log_eq_abs hne,←pow_two,sq_abs]
    rw [logProduct,Finset.sum_insert hi,mul_add,Real.exp_add,hsq]
    rw [show 2*∑ j∈s,Real.log (x-u j)=logProduct s u x by rfl,
      ih (fun j hj=>hx j (mem_insert_of_mem hj))]
    change (x-u i)^2*(∏ j∈s,(x-u j)^2)=∏ j∈insert i s,(x-u j)^2
    rw [Finset.prod_insert hi]

theorem exp_logProduct_ae (s:Finset ι) (u:ι→ℝ) (μ:Measure ℝ) [NullSingletonClass μ]:
    (Real.exp ∘ logProduct s u)=ᵐ[μ] squareProduct s u:=by
  have h:∀ᵐ x ∂μ,∀ i:ι,x≠u i:=ae_all_iff.2 (fun i=>μ.ae_ne (u i))
  exact h.mono (fun x hx=>exp_logProduct_eq s u x (fun i _=>hx i))

/-- Quantitative Jensen lower bound using the actual fixed interval
and all the actual finite roots, with no noncollision assumption. -/
theorem squareProduct_integral_lower (s:Finset ι) (u:ι→ℝ)
    (hu:∀ i∈s,u i∈Icc (0:ℝ) (1/2)):
    (1/8)*Real.exp (-32*(s.card:ℝ))≤
      ∫ x in intervalA..intervalB,squareProduct s u x:=by
  let I:=Ioc intervalA intervalB
  have hab:intervalA≤ intervalB:=by norm_num [intervalA,intervalB]
  have hm:volume I=ENNReal.ofReal (1/8):=by
    change volume (Ioc intervalA intervalB)=ENNReal.ofReal (1/8)
    rw [Real.volume_Ioc]
    congr 1
    norm_num [intervalA,intervalB]
  have hm0:volume I≠0:=by rw [hm];norm_num
  have hmfin:volume I≠⊤:=by rw [hm];simp
  have hmreal:(volume:Measure ℝ).real I=1/8:=by
    rw [measureReal_def,hm,ENNReal.toReal_ofReal (by norm_num)]
  have hl:IntegrableOn (logProduct s u) I volume:=
    (logProduct_integrable s u).1
  have hp:IntegrableOn (squareProduct s u) I volume:=
    ((squareProduct_continuous s u).intervalIntegrable intervalA intervalB).1
  have hae:=exp_logProduct_ae s u (volume.restrict I)
  have he:IntegrableOn (Real.exp ∘ logProduct s u) I volume:=hp.congr hae.symm
  have hJ:=convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn
    isClosed_univ hm0 hmfin (Filter.Eventually.of_forall fun _=>mem_univ _) hl he
  rw [setAverage_eq,setAverage_eq,hmreal,smul_eq_mul,smul_eq_mul] at hJ
  have hcongr:(∫ x in I,Real.exp (logProduct s u x))=∫ x in I,squareProduct s u x:=
    integral_congr_ae hae
  rw [hcongr] at hJ
  change Real.exp ((1/8:ℝ)⁻¹*(∫ x in Ioc intervalA intervalB,logProduct s u x))≤
    (1/8:ℝ)⁻¹*(∫ x in Ioc intervalA intervalB,squareProduct s u x) at hJ
  rw [←intervalIntegral.integral_of_le hab,←intervalIntegral.integral_of_le hab] at hJ
  have hlog:=logProduct_integral_lower s u hu
  have hE:Real.exp (-32*(s.card:ℝ))≤Real.exp ((1/8:ℝ)⁻¹*
      (∫ x in intervalA..intervalB,logProduct s u x)):=by
    apply Real.exp_le_exp.mpr
    norm_num
    linarith
  linarith [hE.trans hJ]

#print axioms shiftedLog_integrable
#print axioms shiftedLog_lower
#print axioms exp_logProduct_eq
#print axioms exp_logProduct_ae
#print axioms squareProduct_integral_lower
end
end WignerPaperIFixedEuler
