module
public import WignerOpposingTubeCircleIntegralJetDot
@[expose] public section

/-! Actual all-order mixed derivative estimate for the periodic
nonstationary angular integral, with N=24 sufficient for the
author's ten ordinary Packet derivatives. The Fourier parameter
can be either μ (small-index complement) or n≥μ (large index).
The physical normalization is (μ/p²)^2, hence no loss from choosing
n in the latter branch. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open scoped ContDiff BigOperators

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tube_angular_exponential_uniform_jets {ι:Type*}
    (ψ:ι→E×ℝ→ℝ) (L:ι→ℝ) (S:ι→Set (E×ℝ))
    (hψ:∀i,ContDiff ℝ ∞ (ψ i)) (hL:∀i,1≤|L i|)
    (hJ:∀ k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈S i,‖iteratedFDeriv ℝ k (ψ i) x‖≤C):
    ∀k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈S i,
      ‖iteratedFDeriv ℝ k (fun y=>tubeAngularExp (L i) (ψ i y)) x‖≤C*|L i|^k:=by
  intro k
  choose A hA hAJ using hJ
  let D:=1+∑ j∈Finset.range (k+1),A j
  have hD:1≤D:=by
    dsimp [D]
    linarith [Finset.sum_nonneg (s:=Finset.range (k+1)) (fun j _=>(hA j).le)]
  refine ⟨(k.factorial:ℝ)*D^k,by positivity,?_⟩
  intro i x hx
  have hD' (j:ℕ) (hj:1≤j) (hjK:j≤k):
      ‖iteratedFDeriv ℝ j (ψ i) x‖≤D^j:=by
    have h:=Finset.single_le_sum (f:=A) (fun l _=>(hA l).le)
      (Finset.mem_range.mpr (by omega:j<k+1))
    have hsum:(∑ j∈Finset.range (k+1),A j)≤D:=by dsimp [D];linarith
    exact ((hAJ j i x hx).trans (h.trans hsum)).trans
      (by simpa only [pow_one] using (pow_le_pow_right₀ hD hj))
  exact (tubeAngularExp_joint_jet_le (hψ i) (hL i) (zero_le_one.trans hD) k x hD').trans_eq (by ring)

theorem tube_periodic_nonstationary_integrand_jets {ι:Type*}
    (ψ:ι→E×ℝ→ℝ) (B:ι→E×ℝ→ℂ) (Q:ι→E×ℝ→ℝ)
    (L p:ι→ℝ) (S:ι→Set (E×ℝ))
    (hψ:∀i,ContDiff ℝ ∞ (ψ i)) (hQ:∀i,ContDiff ℝ ∞ (Q i))
    (hB:∀i,ContDiff ℝ ∞ (B i)) (hL:∀i,1≤|L i|) (hp:∀i,1≤p i)
    (hψJ:∀ k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈S i,‖iteratedFDeriv ℝ k (ψ i) x‖≤C)
    (hQJ:∀ k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈S i,‖iteratedFDeriv ℝ k (Q i) x‖≤C)
    (hBJ:∀ k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈S i,‖iteratedFDeriv ℝ k (B i) x‖≤C*(p i)^k)
    (N k:ℕ):
    ∃ C:ℝ,0<C ∧∀i,∀x∈S i,
      ‖iteratedFDeriv ℝ k (fun y=>tubePeriodicIBPIter (Q i) (B i) N y*
        tubeAngularExp (L i) (ψ i y)) x‖≤C*(p i)^(k+N)*|L i|^k:=by
  have hQ' := tubePeriodicIBPIter_uniform_jets Q B p S hp hQ hB hQJ hBJ N
  have hE' := tube_angular_exponential_uniform_jets ψ L S hψ hL hψJ
  choose A hA hAJ using hQ'
  choose D hD hDJ using hE'
  let A₀:=1+∑ j∈Finset.range (k+1),A j
  let D₀:=1+∑ j∈Finset.range (k+1),D j
  have hA₀:0<A₀:=by dsimp [A₀];linarith [Finset.sum_nonneg (s:=Finset.range (k+1)) (fun j _=>(hA j).le)]
  have hD₀:0<D₀:=by dsimp [D₀];linarith [Finset.sum_nonneg (s:=Finset.range (k+1)) (fun j _=>(hD j).le)]
  have hA' (j:ℕ) (hj:j≤k):A j≤A₀:=by
    exact (Finset.single_le_sum (f:=A) (fun l _=>(hA l).le)
      (Finset.mem_range.mpr (by omega:j<k+1))).trans (by dsimp [A₀];linarith)
  have hD' (j:ℕ) (hj:j≤k):D j≤D₀:=by
    exact (Finset.single_le_sum (f:=D) (fun l _=>(hD l).le)
      (Finset.mem_range.mpr (by omega:j<k+1))).trans (by dsimp [D₀];linarith)
  refine ⟨A₀*D₀*(2:ℝ)^k,by positivity,?_⟩
  intro i x hx
  have hBn:=tubePeriodicIBPIter_smooth (hQ i) (hB i) N
  have hExp:ContDiff ℝ ∞ (fun y=>tubeAngularExp (L i) (ψ i y)):=(tubeAngularExp_smooth (L i)).comp (hψ i)
  apply (norm_iteratedFDeriv_mul_le hBn hExp x (by simp : (k:ℕ∞ω)≤∞)).trans
  calc
    _≤∑ j∈Finset.range (k+1),(k.choose j:ℝ)*(A₀*(p i)^(k+N)*(D₀*|L i|^k)):=by
      apply Finset.sum_le_sum
      intro j hj
      have hj':j≤k:=by have :=Finset.mem_range.mp hj;omega
      have hA'' := (hAJ j i x hx).trans (mul_le_mul (hA' j hj')
        (pow_le_pow_right₀ (hp i) (show j+N≤k+N by omega)) (pow_nonneg (zero_le_one.trans (hp i)) _) hA₀.le)
      have hD'' := (hDJ (k-j) i x hx).trans (mul_le_mul (hD' _ (by omega))
        (pow_le_pow_right₀ (hL i) (by omega : k-j≤k)) (pow_nonneg (abs_nonneg _) _) hD₀.le)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hA'' hD'' (norm_nonneg _) (mul_nonneg hA₀.le (pow_nonneg (zero_le_one.trans (hp i)) _))) (by positivity)
    _=(A₀*D₀*(2:ℝ)^k)*(p i)^(k+N)*|L i|^k:=by
      rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      ring

def tubeNormalizedNonstationaryAngular {ι:Type*}
    (ψ:ι→E×ℝ→ℝ) (B:ι→E×ℝ→ℂ) (L μ p:ι→ℝ) (i:ι) (x:E):ℂ:=
  (μ i/(p i)^2)^2 • tubePeriodicAngularIntegral (ψ i) (B i) (L i) x

variable [ProperSpace E]

theorem tube_periodic_nonstationary_normalized_jets {ι:Type*}
    (ψ D Q:ι→E×ℝ→ℝ) (B:ι→E×ℝ→ℂ) (L μ p:ι→ℝ) (X:ι→Set E)
    (hψ:∀i,ContDiff ℝ ∞ (ψ i)) (hD:∀i,Continuous (D i))
    (hQ:∀i,ContDiff ℝ ∞ (Q i)) (hB:∀i,ContDiff ℝ ∞ (B i))
    (hp:∀ i,1≤p i) (hμ:∀i,(p i)^2≤μ i) (hL:∀i,μ i≤|L i|)
    (hψD:∀i,∀ x:E,∀ θ:ℝ,HasDerivAt (fun t=>ψ i (x,t)) (D i (x,θ)) θ)
    (hQP:∀i,∀x:E,Function.Periodic (fun θ=>Q i (x,θ)) (2*Real.pi))
    (hBP:∀i,∀x:E,Function.Periodic (fun θ=>B i (x,θ)) (2*Real.pi))
    (hWave:∀i,∀x:E,Function.Periodic (fun θ=>tubeAngularExp (L i) (ψ i (x,θ))) (2*Real.pi))
    (hRecip:∀i,∀y∈tsupport (B i),Q i y*D i y=1)
    (hψJ:∀ k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈X i×ˢ Icc (0:ℝ) (2*Real.pi),‖iteratedFDeriv ℝ k (ψ i) x‖≤C)
    (hQJ:∀ k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈X i×ˢ Icc (0:ℝ) (2*Real.pi),‖iteratedFDeriv ℝ k (Q i) x‖≤C)
    (hBJ:∀ k:ℕ,∃ C:ℝ,0<C ∧∀i,∀x∈X i×ˢ Icc (0:ℝ) (2*Real.pi),‖iteratedFDeriv ℝ k (B i) x‖≤C*(p i)^k):
    ∀ k≤10,∃ C:ℝ,0<C ∧∀i,∀x∈X i,
      ‖iteratedFDeriv ℝ k (tubeNormalizedNonstationaryAngular ψ B L μ p i) x‖≤C*(p i)^k:=by
  intro k hk
  have hL1(i:ι):1≤|L i|:=
    (by nlinarith [hp i] : (1:ℝ)≤(p i)^2).trans ((hμ i).trans (hL i))
  obtain ⟨C,hC,hJ⟩:=tube_periodic_nonstationary_integrand_jets ψ B Q L p
    (fun i=>X i×ˢ Icc (0:ℝ) (2*Real.pi)) hψ hQ hB hL1 hp hψJ hQJ hBJ 24 k
  refine ⟨2*Real.pi*C,by positivity,?_⟩
  intro i x hx
  have hp0:0≤p i:=zero_le_one.trans (hp i)
  have hLAbs:0≤|L i|:=abs_nonneg _
  let F:=fun y:E×ℝ=>tubePeriodicIBPIter (Q i) (B i) 24 y*tubeAngularExp (L i) (ψ i y)
  have hF:ContDiff ℝ ∞ F:=(tubePeriodicIBPIter_smooth (hQ i) (hB i) 24).mul
    ((tubeAngularExp_smooth (L i)).comp (hψ i))
  have hL0:L i≠0:=abs_pos.mp (zero_lt_one.trans_le (hL1 i))
  have hEq:tubePeriodicAngularIntegral (ψ i) (B i) (L i)=
      fun x=>((L i:ℂ)⁻¹)^24 • tubeCircleIntegral F x:=by
    funext y
    exact tube_periodic_ibp_iter hL0 (hQ i) (hB i) (hD i) y (hψD i y)
      (hQP i) (hBP i) (hWave i y) (hRecip i) 24
  have hInt:=tubeCircleIntegral_jet_le F hF k x (C:=C*(p i)^(k+24)*|L i|^k)
    (mul_nonneg (mul_nonneg hC.le (pow_nonneg hp0 _)) (pow_nonneg hLAbs _)) (fun θ hθ=>hJ i (x,θ) ⟨hx,hθ⟩)
  have hIntSmooth:=tubeCircleIntegral_smooth hF
  have hG:ContDiff ℝ ∞ (fun y=>((L i:ℂ)⁻¹)^24 • tubeCircleIntegral F y):=by
    simp only [smul_eq_mul]
    exact contDiff_const.mul hIntSmooth
  unfold tubeNormalizedNonstationaryAngular
  rw [hEq,iteratedFDeriv_const_smul_apply' ((hG.of_le (by simp)).contDiffAt),norm_smul,
    iteratedFDeriv_const_smul_apply' ((hIntSmooth.of_le (by simp)).contDiffAt),norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  have hDec:=tube_nonstationary_scale_decay (hp i) ((hμ i).trans (hL i)) hk
  have hμ0:0<μ i:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le (hp i))) (hμ i)
  have hAbsL : 0 < |L i| := zero_lt_one.trans_le (hL1 i)
  have hScale:(μ i/(p i)^2)^2*((p i)^2/|L i|)^2≤1:=by
    rw [←mul_pow,show μ i/(p i)^2*((p i)^2/|L i|)=μ i/|L i| by
      field_simp [(zero_lt_one.trans_le (hp i)).ne',hAbsL.ne']]
    exact pow_le_one₀ (div_nonneg hμ0.le hAbsL.le) ((div_le_one hAbsL).2 (hL i))
  calc
    _≤(μ i/(p i)^2)^2*((|L i|⁻¹)^24*(2*Real.pi*(C*(p i)^(k+24)*|L i|^k))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hInt (by positivity)) (by positivity)
    _=(2*Real.pi*C)*((μ i/(p i)^2)^2*((|L i|⁻¹)^24*((p i)^(k+24)*|L i|^k))):=by ring
    _≤(2*Real.pi*C)*((μ i/(p i)^2)^2*((p i)^k*((p i)^2/|L i|)^2)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDec (sq_nonneg _)) (by positivity)
    _=(2*Real.pi*C)*(p i)^k*((μ i/(p i)^2)^2*((p i)^2/|L i|)^2):=by ring
    _≤(2*Real.pi*C)*(p i)^k:=by
      simpa using mul_le_mul_of_nonneg_left hScale (by positivity : 0≤(2*Real.pi*C)*(p i)^k)

#print axioms tube_angular_exponential_uniform_jets
#print axioms tube_periodic_nonstationary_integrand_jets
#print axioms tube_periodic_nonstationary_normalized_jets
end Wigner.Opposing.Tube
