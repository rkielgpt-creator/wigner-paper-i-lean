module
public import WignerOpposingTubePeriodicGuardedIBPDot
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
@[expose] public section

/-! Uniform mixed Fréchet jets for the actual angular IBP recursion.
Reciprocal derivatives cost a fixed constant; each angular
differentiation of the dressed amplitude costs exactly one angular
scale p. Repeated differentiation of the normalized oscillatory
exponential costs L per ordinary derivative. No bound on an
unbounded n/μ derivative is present. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff BigOperators

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tubeThetaDerivative_jet_le {F:E×ℝ→ℂ} (hF:ContDiff ℝ ∞ F)
    (n:ℕ) (x:E×ℝ):
    ‖iteratedFDeriv ℝ n (tubeThetaDerivative F) x‖≤‖iteratedFDeriv ℝ (n+1) F x‖:=by
  let L:=ContinuousLinearMap.apply ℝ ℂ ((0,1):E×ℝ)
  have hv:‖((0,1):E×ℝ)‖=1:=by simp [Prod.norm_def]
  have hL:‖L‖≤1:=by
    apply L.opNorm_le_bound zero_le_one
    intro f
    change ‖f (0,1)‖≤_
    exact (f.le_opNorm (0,1)).trans_eq (by rw [hv,mul_one,one_mul])
  have h:=L.norm_iteratedFDeriv_comp_left (n:=n)
    ((hF.fderiv_right (m:=∞) (by simp)).contDiffAt (x:=x)) (by simp)
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) hL)

theorem tubePeriodicIBPStep_jet_le {Q:E×ℝ→ℝ} {B:E×ℝ→ℂ}
    (hQ:ContDiff ℝ ∞ Q) (hB:ContDiff ℝ ∞ B) (n:ℕ) (x:E×ℝ):
    ‖iteratedFDeriv ℝ n (tubePeriodicIBPStep Q B) x‖≤
      ∑ i ∈ Finset.range (n+2),((n+1).choose i:ℝ)*
        ‖iteratedFDeriv ℝ i Q x‖*‖iteratedFDeriv ℝ (n+1-i) B x‖:=by
  let F:=fun y:E×ℝ=>(Q y:ℂ)*B y
  have hQ':ContDiff ℝ ∞ (fun y:E×ℝ=>(Q y:ℂ)):=Complex.ofRealCLM.contDiff.comp hQ
  have hF:ContDiff ℝ ∞ F:=hQ'.mul hB
  have hD:=tubeThetaDerivative_smooth hF
  change ‖iteratedFDeriv ℝ n (fun y=>Complex.I • tubeThetaDerivative F y) x‖≤_
  rw [iteratedFDeriv_const_smul_apply' ((hD.of_le (by simp)).contDiffAt),
    norm_smul,Complex.norm_I,one_mul]
  apply (tubeThetaDerivative_jet_le hF n x).trans
  have hmul:=norm_iteratedFDeriv_mul_le hQ' hB x (n:=n+1) (by simp)
  apply hmul.trans_eq
  apply Finset.sum_congr rfl
  intro i hi
  rw [show (fun y:E×ℝ=>(Q y:ℂ))=Complex.ofRealLI∘Q from rfl,
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hQ.contDiffAt (by simp : (i:ℕ∞ω)≤∞)]

theorem tubePeriodicIBPIter_smooth {Q:E×ℝ→ℝ} {B:E×ℝ→ℂ}
    (hQ:ContDiff ℝ ∞ Q) (hB:ContDiff ℝ ∞ B) (N:ℕ):
    ContDiff ℝ ∞ (tubePeriodicIBPIter Q B N):=by
  induction N with
  | zero=>exact hB
  | succ n ih=>exact tubePeriodicIBPStep_smooth hQ ih

theorem tubePeriodicIBPIter_uniform_jets {ι:Type*}
    (Q:ι→E×ℝ→ℝ) (B:ι→E×ℝ→ℂ) (p:ι→ℝ) (S:ι→Set (E×ℝ))
    (hp:∀i,1≤p i) (hQ:∀i,ContDiff ℝ ∞ (Q i)) (hB:∀i,ContDiff ℝ ∞ (B i))
    (hQJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀ i,∀x∈S i,‖iteratedFDeriv ℝ k (Q i) x‖≤C)
    (hBJ:∀k:ℕ,∃ C:ℝ,0<C ∧∀ i,∀x∈S i,‖iteratedFDeriv ℝ k (B i) x‖≤C*(p i)^k):
    ∀ N k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈S i,
      ‖iteratedFDeriv ℝ k (tubePeriodicIBPIter (Q i) (B i) N) x‖≤C*(p i)^(k+N):=by
  intro N
  induction N with
  | zero=>
    intro k
    simpa [tubePeriodicIBPIter] using hBJ k
  | succ N ih=>
    intro k
    choose A hA hQA using hQJ
    choose D hD hBD using ih
    let QA:=1+∑ j∈Finset.range (k+2),A j
    let BD:=1+∑ j∈Finset.range (k+2),D j
    have hQApos:0<QA:=by dsimp [QA]; linarith [Finset.sum_nonneg (s:=Finset.range (k+2)) (fun j _=>(hA j).le)]
    have hBDpos:0<BD:=by dsimp [BD]; linarith [Finset.sum_nonneg (s:=Finset.range (k+2)) (fun j _=>(hD j).le)]
    have hA' (j:ℕ) (hj:j≤k+1):A j≤QA:=by
      have hh:=Finset.single_le_sum (f:=A) (fun l _=>(hA l).le)
        (Finset.mem_range.mpr (by omega:j<k+2))
      exact hh.trans (by dsimp [QA];linarith)
    have hD' (j:ℕ) (hj:j≤k+1):D j≤BD:=by
      have hh:=Finset.single_le_sum (f:=D) (fun l _=>(hD l).le)
        (Finset.mem_range.mpr (by omega:j<k+2))
      exact hh.trans (by dsimp [BD];linarith)
    refine ⟨QA*BD*(2:ℝ)^(k+1),by positivity,?_⟩
    intro i x hx
    have hS:=tubePeriodicIBPIter_smooth (hQ i) (hB i) N
    change ‖iteratedFDeriv ℝ k (tubePeriodicIBPStep (Q i)
      (tubePeriodicIBPIter (Q i) (B i) N)) x‖≤_
    refine (tubePeriodicIBPStep_jet_le (hQ i) hS k x).trans ?_
    calc
      _≤∑ j∈Finset.range (k+2),((k+1).choose j:ℝ)*
          (QA*BD*(p i)^(k+N+1)):=by
        apply Finset.sum_le_sum
        intro j hj
        have hj':j≤k+1:=by have :=Finset.mem_range.mp hj;omega
        have hq:‖iteratedFDeriv ℝ j (Q i) x‖≤QA:=(hQA j i x hx).trans (hA' j hj')
        have hb:‖iteratedFDeriv ℝ (k+1-j) (tubePeriodicIBPIter (Q i) (B i) N) x‖≤BD*(p i)^(k+N+1):=by
          apply (hBD (k+1-j) i x hx).trans
          exact mul_le_mul (hD' _ (by omega)) (pow_le_pow_right₀ (hp i) (by omega))
            (pow_nonneg (zero_le_one.trans (hp i)) _) hBDpos.le
        rw [mul_assoc,show QA*BD*(p i)^(k+N+1)=QA*(BD*(p i)^(k+N+1)) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hq hb (norm_nonneg _) hQApos.le) (by positivity)
      _=(QA*BD*(2:ℝ)^(k+1))*(p i)^(k+(N+1)):=by
        rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
        push_cast
        rw [show k+N+1=k+(N+1) by omega]
        ring

theorem tubeAngularExp_smooth (L:ℝ):ContDiff ℝ ∞ (tubeAngularExp L):=by
  unfold tubeAngularExp
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem tubeAngularExp_iterated (L:ℝ) (n:ℕ) :
    iteratedDeriv n (tubeAngularExp L)=fun x=>(Complex.I*(L:ℂ))^n*tubeAngularExp L x:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have hd:deriv (tubeAngularExp L)=fun x=>(Complex.I*(L:ℂ))*tubeAngularExp L x:=by
      funext x
      have h:=(((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I*(L:ℂ))).cexp
      unfold tubeAngularExp
      simpa [mul_comm,mul_left_comm,mul_assoc] using h.deriv
    rw [iteratedDeriv_succ',hd]
    funext x
    rw [iteratedDeriv_const_mul_field,ih,pow_succ]
    ring

theorem tubeAngularExp_jet_norm (L:ℝ) (n:ℕ) (x:ℝ):
    ‖iteratedFDeriv ℝ n (tubeAngularExp L) x‖=|L|^n:=by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,tubeAngularExp_iterated,norm_mul,norm_pow,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hv:‖tubeAngularExp L x‖=1:=by
    unfold tubeAngularExp
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  rw [hv,mul_one]

theorem tubeAngularExp_joint_jet_le {ψ:E×ℝ→ℝ} (hψ:ContDiff ℝ ∞ ψ)
    {L D:ℝ} (hL:1≤|L|) (_hD:0≤D) (n:ℕ) (x:E×ℝ)
    (hψJ:∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i ψ x‖ ≤ D^i):
    ‖iteratedFDeriv ℝ n (fun y=>tubeAngularExp L (ψ y)) x‖≤
      (n.factorial:ℝ)*|L|^n*D^n:=by
  exact norm_iteratedFDeriv_comp_le (tubeAngularExp_smooth L) hψ (by simp) x
    (fun i hi=>by rw [tubeAngularExp_jet_norm];exact pow_le_pow_right₀ hL hi) hψJ

#print axioms tubeThetaDerivative_jet_le
#print axioms tubePeriodicIBPStep_jet_le
#print axioms tubePeriodicIBPIter_smooth
#print axioms tubePeriodicIBPIter_uniform_jets
#print axioms tubeAngularExp_iterated
#print axioms tubeAngularExp_jet_norm
#print axioms tubeAngularExp_joint_jet_le
end Wigner.Opposing.Tube
