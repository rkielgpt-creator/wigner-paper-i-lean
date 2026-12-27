module
public import OpposingCutoffPair

@[expose] public section

/-!
Paper I, supplement, Lemma 6.3. Fourier moments become positive-order
derivatives of the cutoff. The differentiated integrand is again a
finite sum of conjugated multipliers. This is the all-order Taylor
argument in translation coordinates.
-/
noncomputable section
namespace Flandrin.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

def moment (v : V) (Q : 𝓢(V, ℂ)) : 𝓢(V,ℂ) :=
  (2 * (π:ℂ) * Complex.I)⁻¹ • ∂_{v} Q

theorem moment_fourier (Q : 𝓢(V,ℂ)) (v w : V) :
    (𝓕 (moment v Q)) w = (⟪w,v⟫:ℂ) * (𝓕 Q) w := by
  have h : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have hd : 2 * (π:ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      Complex.I_ne_zero
  rw [moment,fourier_smul,SchwartzMap.fourier_lineDerivOp_eq,inv_smul_smul₀ hd,
    SchwartzMap.smulLeftCLM_apply_apply h, Complex.real_smul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem moment_local_zero {Q : 𝓢(V,ℂ)} {x : V} {c : ℂ}
    (h : (Q : V → ℂ) =ᶠ[𝓝 x] (fun _ => c)) (v : V) :
    (moment v Q : V → ℂ) =ᶠ[𝓝 x] (fun _ => 0) := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [moment, smul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    hy, fderiv_const_apply, zero_apply, smul_zero]

def quad (b : OrthonormalBasis ι ℝ V) (a : ι × ι → ℝ) (w : V) : ℝ :=
  ∑ i, a i * ⟪w,b i.1⟫ * ⟪w,b i.2⟫

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem quad_continuous (b : OrthonormalBasis ι ℝ V) (a : ι × ι → ℝ) :
    Continuous (quad b a) := by
  unfold quad
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem directional (b : OrthonormalBasis ι ℝ V) (H : 𝓢(V,ℂ)) (x w : V) :
    fderiv ℝ H x w = ∑ i, (⟪w,b i⟫:ℂ) * ∂_{b i} H x := by
  have he := congrArg (fderiv ℝ H x) (b.sum_repr w)
  simpa only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,real_inner_comm w,
    Complex.real_smul,SchwartzMap.lineDerivOp_apply_eq_fderiv] using he.symm

def slope (b : OrthonormalBasis ι ℝ V) (a : ι × ι → ℝ)
    (Q H : 𝓢(V,ℂ)) (T : 𝓢(V,ℂ) → 𝓢(V,ℂ) → ℂ) : ℂ :=
  (∑ i, T (moment (b i) Q) (∂_{b i} H)) +
    ∑ i : ι × ι, ((a i : ℂ)*Complex.I) * T (moment (b i.1) (moment (b i.2) Q)) H


set_option maxHeartbeats 1000000 in
theorem density_deriv (b : OrthonormalBasis ι ℝ V) (a : ι × ι → ℝ)
    (G : V → V) (Q H : 𝓢(V,ℂ)) (g : V → ℂ) (p : V × V) (t : ℝ) :
    HasDerivAt (fun u => integrand G (quad b a) Q H g u p)
      (slope b a Q H (fun q h => integrand G (quad b a) q h g t p)) t := by
  have hx : HasDerivAt (fun u : ℝ => p.2 + u • p.1) p.1 t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const p.1).const_add p.2
  have hh := (H.hasFDerivAt _).comp_hasDerivAt t hx
  have he := ((((hasDerivAt_id' t).mul_const (quad b a p.1)).ofReal_comp).mul_const
    Complex.I).cexp
  have he' := ((he.const_mul ((𝓕 Q) p.1 * wave (2*π*⟪p.1,G p.2⟫))).mul hh).mul_const (g p.2)
  convert he' using 1
  · rfl
  rw [directional b]
  simp only [slope,integrand,density,moment_fourier,Function.comp_apply,
    wave,one_mul,quad,Complex.ofReal_sum,Complex.ofReal_mul]
  simp only [Finset.mul_sum,Finset.sum_mul,add_mul]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

#print axioms moment_fourier
#print axioms moment_local_zero
#print axioms density_deriv
end Flandrin.OpposingCutoff
