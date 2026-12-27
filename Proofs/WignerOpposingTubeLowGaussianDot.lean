module
public import WignerOpposingTubeGaussianJetsDot
public import WignerOpposingTubeResidualDot
public import WignerOpposingTubeAngularDampingDot
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Literal low/intermediate normalized Gaussian residual, with its
original complex exponent and every fixed coordinate derivative.
No replacement of the Gaussian by an abstract amplitude. -/
noncomputable section
namespace Wigner.Opposing.Tube
open scoped ContDiff BigOperators
open Set

theorem scalarProd_scale (a c : ℝ) (x y : Fin 4→ℝ) :
    scalarProd (fun i => a*x i) (fun i => c*y i)=a*c*scalarProd x y := by
  unfold scalarProd
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem scalarProd_abs_energy (X Y : Fin 4→ℝ) :
    |scalarProd X Y|≤(squareNorm X+squareNorm Y)/2 := by
  have hp := squareNorm_nonneg (fun i => 1*X i+1*Y i)
  have hn := squareNorm_nonneg (fun i => 1*X i+(-1)*Y i)
  rw [squareNorm_mix] at hp hn
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def residualIndex : Fin 6→ResidualPart :=
  ![.ARe,.BRe,.CRe,.AIm,.BIm,.CIm]

def lowWeights (X Y : Fin 4→ℝ) : Fin 6→ℂ :=
  ![-(squareNorm X:ℂ),-(squareNorm Y:ℂ),scalarProd X Y,
    -(squareNorm X:ℂ)*Complex.I,-(squareNorm Y:ℂ)*Complex.I,(scalarProd X Y:ℂ)*Complex.I]

def lowResidualExponent (b : ℝ) (X Y : Fin 4→ℝ) : LowResidualPoint→ℂ :=
  coeffExponent (fun i => lowResidualCoeff b (residualIndex i)) (lowWeights X Y)

theorem lowWeights_bound (X Y : Fin 4→ℝ) (i : Fin 6) :
    ‖lowWeights X Y i‖≤1+(squareNorm X+squareNorm Y) := by
  have hx := squareNorm_nonneg X
  have hy := squareNorm_nonneg Y
  have hd := scalarProd_abs_energy X Y
  fin_cases i <;>
    simp [lowWeights,Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg hx,abs_of_nonneg hy] <;> linarith

/-- The same residual used in §6.4, obtained by subtracting just
the undamped phase from the true scaled kernel exponent. -/
theorem low_residual_exponent_exact {b R q z t : ℝ} (hb : 0<b)
    (hR : 0<R) (hq : 0<q) (hz : 0<z) (ht : 0<t) (X Y : Fin 4→ℝ) :
    let τ := q*z
    let σ := 1/R
    let p : LowResidualPoint := (σ/q,((q,gamma b τ t),z))
    let x := fun i : Fin 4 => Real.sqrt R*X i
    let y := fun i : Fin 4 => q*Real.sqrt R*Y i
    lowResidualExponent b X Y p =
      exponent b (frequency σ τ) t x y-exponent b (frequency 0 τ) t x y := by
  intro τ σ p x y
  have hτ : 0<τ := by unfold τ; positivity
  have hσ : 0<σ := by unfold σ; positivity
  have hX : squareNorm x=R*squareNorm X := by unfold x; rw [squareNorm_scale,Real.sq_sqrt hR.le]
  have hY : squareNorm y=q^2*R*squareNorm Y := by unfold y; rw [squareNorm_scale,mul_pow,Real.sq_sqrt hR.le]
  have hD : scalarProd x y=q*R*scalarProd X Y := by
    unfold x y
    rw [scalarProd_scale,show Real.sqrt R*(q*Real.sqrt R)=q*(Real.sqrt R)^2 by ring,Real.sq_sqrt hR.le]
  obtain ⟨hA,hB,hC,hAi,hBi,hCi⟩ := low_residuals_exact (σ:=σ) hb hσ hq hz ht
  change (1/σ)*(coeffA b (frequency σ τ) t).re=lowARe b p.1 p.2 at hA
  change q^2/σ*(coeffB b (frequency σ τ) t).re=lowBRe b p.1 p.2 at hB
  change q/σ*(coeffC b (frequency σ τ) t).re=lowCRe b p.1 p.2 at hC
  change 1/σ*((coeffA b (frequency σ τ) t).im-alpha b τ t)=lowAIm b p.1 p.2 at hAi
  change q^2/σ*((coeffB b (frequency σ τ) t).im-beta b τ t)=lowBIm b p.1 p.2 at hBi
  change q/σ*((coeffC b (frequency σ τ) t).im-gamma b τ t)=lowCIm b p.1 p.2 at hCi
  have hs : σ⁻¹=R := by unfold σ; simp [one_div]
  simp only [div_eq_mul_inv,hs,one_mul] at hA hB hC hAi hBi hCi
  obtain ⟨ha,hb',hc⟩ := undamped_coefficients hb.ne' hτ.ne' t
  unfold lowResidualExponent coeffExponent
  simp only [Fin.sum_univ_six,residualIndex,lowWeights,lowResidualCoeff,
    Matrix.cons_val_zero]
  unfold exponent
  rw [ha,hb',hc,hX,hY,hD]
  apply Complex.ext <;>
    simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      pow_two] <;>
    simp only [←hA,←hB,←hC,←hAi,←hBi,←hCi] <;> ring

/-- Every fixed order of the actual low Gaussian residual amplitude
is uniformly exponentially damped, including the very small q regime.
The norm of the Fréchet derivative simultaneously controls all mixed
parameter derivatives. The frequency chart K is any compact subset
of the positive normalized domain, including q=0 when valid. -/
theorem low_actual_gaussian_all_jets {b : ℝ} (hb : 1≤b)
    {K : Set BandPoint} (hK : IsCompact K) (hsub : K⊆normalizedDomain b)
    (n : ℕ) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧
      ∀ {R q z t : ℝ} (X Y : Fin 4→ℝ),
        0<R → 1/R≤q → 0<q → q≤1 → 0<z → z≤2 → 0<t →
        |gamma b (q*z) t|≤1 → ((q,gamma b (q*z) t),z)∈K →
        ‖iteratedFDeriv ℝ n (fun p => Complex.exp (lowResidualExponent b X Y p))
          ((1/R)/q,((q,gamma b (q*z) t),z))‖≤
          C*Real.exp (-c*(squareNorm X+squareNorm Y)) := by
  have hb0 : 0<b := zero_lt_one.trans_le hb
  let L := 4*b*((2+8*b)^2+(8*b)^2+3^2+1)
  have hL : 0<L := by unfold L; positivity
  obtain ⟨C,hC,hbound⟩ := compact_coefficient_gaussian_jets
    (K:=Icc (0:ℝ) 1 ×ˢ K) (U:=lowResidualDomain b)
    (f:=fun i : Fin 6 => lowResidualCoeff b (residualIndex i))
    (isCompact_Icc.prod hK) (lowResidualDomain_open b)
    (fun _ hp => hsub hp.2)
    (fun i => lowResidualCoeff_smooth hb0 (residualIndex i))
    n (c:=1/L) (by positivity)
  refine ⟨C,(1/L)/2,hC,by positivity,?_⟩
  intro R q z t X Y hR hRq hq hq1 hz hz2 ht hg hk
  let p : LowResidualPoint := ((1/R)/q,((q,gamma b (q*z) t),z))
  let Q := squareNorm X+squareNorm Y
  have hQ : 0≤Q := add_nonneg (squareNorm_nonneg X) (squareNorm_nonneg Y)
  have hp : p∈Icc (0:ℝ) 1 ×ˢ K :=
    ⟨⟨by positivity,(div_le_one hq).mpr hRq⟩,hk⟩
  have hco := low_actual_normalized_gaussian hb hR hRq hq hq1 hz hz2 rfl ht.le hg X Y
  have hrex := low_residual_exponent_exact hb0 hR hq hz ht X Y
  change lowResidualExponent b X Y p= _ at hrex
  have hτ : 0<q*z := by positivity
  obtain ⟨ha,hb',hc⟩ := undamped_coefficients hb0.ne' hτ.ne' t
  have hzero : (exponent b (frequency 0 (q*z)) t
        (fun i => Real.sqrt R*X i) (fun i => q*Real.sqrt R*Y i)).re=0 := by
    unfold exponent
    rw [ha,hb',hc]
    simp [Complex.mul_re]
  have hdecay : (lowResidualExponent b X Y p).re≤ -(1/L)*Q := by
    rw [hrex,Complex.sub_re,hzero,sub_zero]
    change Q≤L*(-_) at hco
    have hd : Q/L≤ - (exponent b (frequency (1/R) (q*z)) t
          (fun i => Real.sqrt R*X i) (fun i => q*Real.sqrt R*Y i)).re :=
      (div_le_iff₀ hL).mpr (by simpa [mul_comm] using hco)
    linarith only [hd,show Q/L=(1/L)*Q by ring]
  exact hbound (lowWeights X Y) Q p hp hQ (lowWeights_bound X Y) hdecay

#print axioms scalarProd_abs_energy
#print axioms low_residual_exponent_exact
#print axioms low_actual_gaussian_all_jets

end Wigner.Opposing.Tube
