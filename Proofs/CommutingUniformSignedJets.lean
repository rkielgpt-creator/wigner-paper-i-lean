module
public import CommutingNormalizedBulkJets
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace Flandrin
open Real Filter Set Finset
open scoped Topology ContDiff
noncomputable section
theorem normalized_signed_bulk_jets :
 ∃K:ℝ,1≤K∧∀n:ℕ,40≤2*(n:ℝ)+1→ Jet2Bound (signedBulk n) K:=by
 obtain ⟨C,hC,HC⟩:=normalized_cut_jet_bound
 refine ⟨7560*C+1,by linarith,?_⟩
 intro n hE
 let E:=2*(n:ℝ)+1
 have hE':40≤E:=hE
 have hp:0<E:=by linarith
 let U:=fun t:ℝ=>bulkCut (t/E)
 let V:=fun t:ℝ=>sqrt E*wLag n t
 have hU:ContDiff ℝ ∞ U:=bulkCut.contDiff.comp (show ContDiff ℝ ∞ (fun x:ℝ=>x/E) by fun_prop)
 have hvpol:ContDiff ℝ ∞ (fun x:ℝ=>(lagP n).eval x):=(lagP n).contDiff_aeval ∞
 have hvpol2:ContDiff ℝ ∞ (fun t:ℝ=>(lagP n).eval (2*t)):=hvpol.comp (show ContDiff ℝ ∞ (fun t:ℝ=>2*t) by fun_prop)
 have hV:ContDiff ℝ ∞ V:=by dsimp only [V,wLag];fun_prop
 have he:signedBulk n=U*V:=by
  funext t;change _=bulkCut (t/E)*(sqrt E*wLag n t);rw [wLag_actual];unfold signedBulk;dsimp [E];ring
 have hj(t:ℝ)(j:ℕ)(hj:j≤2):|iteratedDeriv j (U*V) t|≤7560*C+1:=by
  by_cases hb:t/E∈Icc (1/20:ℝ) (19/20)
  · rw [iteratedDeriv_mul (hU.of_le (by exact_mod_cast (le_top : (j:WithTop ℕ) ≤ ⊤))).contDiffAt (hV.of_le (by exact_mod_cast (le_top : (j:WithTop ℕ) ≤ ⊤))).contDiffAt]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans (b := ∑ _i ∈ range (j+1), (4*C*630))
    · apply sum_le_sum
      intro i hi
      have h1:i≤j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hn:(j.choose i:ℝ)≤4:=by
       have h2:2^j≤4:=by interval_cases j <;> decide
       exact_mod_cast (Nat.choose_le_two_pow j i).trans h2
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul hn (HC E (by linarith) i (h1.trans hj) t) (abs_nonneg _) (by norm_num)) (weighted_mode_jet_in_band n hE hb (j-i) (by omega)) (abs_nonneg _) (by positivity)
    · simp only [sum_const,card_range,nsmul_eq_mul]
      have hcast:(j:ℝ)≤2:=by exact_mod_cast hj
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hcast) hC.le]
  · have ht:∀ᶠ v in 𝓝 t,v/E∉Icc (1/20:ℝ) (19/20):=(isClosed_Icc.preimage (by fun_prop:Continuous (fun v:ℝ=>v/E))).isOpen_compl.mem_nhds hb
    have ev:U*V=ᶠ[𝓝 t] (fun _=>0):=by
     filter_upwards [ht] with v hv
     have hz:bulkCut (v/E)=0:=by contrapose! hv;exact bulk_local hp hv
     change bulkCut (v/E)*V v=0;rw [hz,zero_mul]
    rw [ev.iteratedDeriv_eq j]
    simp [iteratedDeriv_const] <;> positivity
 have hd:ContDiff ℝ ∞ (signedBulk n):=by rw [he];exact hU.mul hV
 refine ⟨hd.differentiable (by simp),(hd.of_le (show (2:WithTop ℕ∞)≤∞ by decide)).differentiable_deriv_two,?_,?_,?_⟩
 · intro t;simpa only [←he,iteratedDeriv_zero] using hj t 0 (by decide)
 · intro t;simpa only [←he,iteratedDeriv_one] using hj t 1 (by decide)
 · intro t;simpa only [←he,iteratedDeriv_succ,iteratedDeriv_zero] using hj t 2 (by decide)
#print axioms normalized_signed_bulk_jets
end
end Flandrin