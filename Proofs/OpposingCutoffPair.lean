module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Paper I, supplement, Lemma 6.3. OUR-ADAPTATION of caustic.tex.
The conjugated Fourier multiplier is written in translation coordinates.
The transform in Mathlib uses 2π, so the angular gradient is divided by
2π in G. The second-order phase A is in angular units.
-/
noncomputable section
namespace Flandrin.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def ltwo (h : V → ℂ) : ℝ := √(∫ x, ‖h x‖ ^ 2)

theorem ltwo_nonneg (h : V → ℂ) : 0 ≤ ltwo h := Real.sqrt_nonneg _

theorem ltwo_sq (h : V → ℂ) : (ltwo h)^2 = ∫ x, ‖h x‖ ^ 2 :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem translated_pair_le (H : 𝓢(V, ℂ)) (w : V) {g : V → ℂ} (hg : MemLp g 2) :
    (∫ x, ‖H (x+w)‖ * ‖g x‖) ≤ ltwo H * ltwo g := by
  have hu : MemLp (fun x => ‖H (x+w)‖) (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat]
    exact ((H.memLp 2 two_ne_zero).comp_measurePreserving (measurePreserving_add_right volume w)).norm
  have hv : MemLp (fun x => ‖g x‖) (ENNReal.ofReal 2) := by
    rw [ENNReal.ofReal_ofNat]
    exact hg.norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _) hu hv
  rw [integral_add_right_eq_self (fun x => ‖H x‖ ^ (2:ℝ)) w] at h
  simpa only [ltwo, Real.sqrt_eq_rpow, Real.rpow_ofNat] using h

def wave (u : ℝ) : ℂ := Complex.exp ((u:ℂ) * Complex.I)

@[simp] theorem norm_wave (u : ℝ) : ‖wave u‖ = 1 := Complex.norm_exp_ofReal_mul_I u

def density (G : V → V) (A : V → ℝ) (Q H : 𝓢(V, ℂ)) (t : ℝ) (p : V × V) : ℂ :=
  (𝓕 Q) p.1 * wave (2*π*⟪p.1,G p.2⟫) * wave (t*A p.1) * H (p.2 + t • p.1)

def family (G : V → V) (A : V → ℝ) (Q H : 𝓢(V, ℂ)) (t : ℝ) (x : V) : ℂ :=
  ∫ w, density G A Q H t (w,x)

def integrand (G : V → V) (A : V → ℝ) (Q H : 𝓢(V, ℂ)) (g : V → ℂ)
    (t : ℝ) (p : V × V) : ℂ := density G A Q H t p * g p.2

def pairing (G : V → V) (A : V → ℝ) (Q H : 𝓢(V, ℂ)) (g : V → ℂ) (t : ℝ) : ℂ :=
  ∫ p, integrand G A Q H g t p ∂(volume.prod volume)

def major (Q H : 𝓢(V, ℂ)) (g : V → ℂ) (p : V × V) : ℝ :=
  ‖(𝓕 Q) p.1‖ * ‖g p.2‖ * SchwartzMap.seminorm ℝ 0 0 H

variable {G : V → V} {A : V → ℝ} (Q H : 𝓢(V,ℂ)) {g : V → ℂ}

theorem density_norm (G : V → V) (A : V → ℝ) (t : ℝ) (p : V × V) :
    ‖density G A Q H t p‖ = ‖(𝓕 Q) p.1‖ * ‖H (p.2 + t • p.1)‖ := by
  simp only [density,norm_mul,norm_wave,mul_one]

theorem density_continuous (hG : Continuous G) (hA : Continuous A) (t : ℝ) :
    Continuous (density G A Q H t) := by
  unfold density wave
  have hq := (𝓕 Q).continuous
  have hh := H.continuous
  fun_prop

theorem density_integrable (hG : Continuous G) (hA : Continuous A) (t : ℝ) :
    Integrable (density G A Q H t) (volume.prod volume) := by
  apply (integrable_prod_iff (density_continuous Q H hG hA t).aestronglyMeasurable).mpr
  constructor
  · refine ae_of_all _ fun w => ?_
    have h := (density_continuous Q H hG hA t).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : V => (w,x)))
    exact ((H.integrable.comp_add_right (t • w)).norm.const_mul ‖(𝓕 Q) w‖).mono'
      h.aestronglyMeasurable (ae_of_all _ fun x => (density_norm Q H G A t (w,x)).le)
  · simp only [density_norm,integral_const_mul]
    exact (𝓕 Q).integrable.norm.mul_const (∫ x, ‖H x‖) |>.congr
      (ae_of_all _ fun w => congrArg (fun u => ‖(𝓕 Q) w‖ * u)
        (integral_add_right_eq_self (fun x => ‖H x‖) (t • w)).symm)

theorem family_integrable (hG : Continuous G) (hA : Continuous A) (t : ℝ) :
    Integrable (family G A Q H t) :=
  (density_integrable Q H hG hA t).integral_prod_right

theorem family_norm_le (G : V → V) (A : V → ℝ) (t : ℝ) (x : V) :
    ‖family G A Q H t x‖ ≤ (∫ w, ‖(𝓕 Q) w‖) * SchwartzMap.seminorm ℝ 0 0 H := by
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le ((𝓕 Q).integrable.norm.mul_const _)
  refine ae_of_all _ fun w => ?_
  rw [density_norm]
  exact mul_le_mul_of_nonneg_left (H.norm_le_seminorm ℝ _) (norm_nonneg _)

theorem family_memLp (hG : Continuous G) (hA : Continuous A) (t : ℝ) :
    MemLp (family G A Q H t) 2 := by
  have hi := family_integrable Q H hG hA t
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  simp_rw [sq]
  apply hi.norm.mul_bdd hi.norm.aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [norm_norm]; exact family_norm_le Q H G A t x

theorem major_integrable (hg : Integrable g) :
    Integrable (major Q H g) (volume.prod volume) :=
  ((𝓕 Q).integrable.norm.mul_prod hg.norm).mul_const _

theorem integrand_le (G : V → V) (A : V → ℝ) (g : V → ℂ) (t : ℝ) (p : V × V) :
    ‖integrand G A Q H g t p‖ ≤ major Q H g p := by
  rw [integrand,norm_mul,density_norm,major,mul_right_comm]
  exact mul_le_mul_of_nonneg_left (H.norm_le_seminorm ℝ _) (by positivity)

theorem integrand_integrable (hG : Continuous G) (hA : Continuous A)
    (hg : Integrable g) (t : ℝ) :
    Integrable (integrand G A Q H g t) (volume.prod volume) :=
  (major_integrable Q H hg).mono' ((density_continuous Q H hG hA t).aestronglyMeasurable.mul
    hg.aestronglyMeasurable.comp_snd) (ae_of_all _ (integrand_le Q H G A g t))

theorem pairing_eq (hG : Continuous G) (hA : Continuous A) (hg : Integrable g) (t : ℝ) :
    pairing G A Q H g t = ∫ x, family G A Q H t x * g x := by
  rw [pairing, integral_prod_symm _ (integrand_integrable Q H hG hA hg t)]
  simp only [family, integrand, integral_mul_const]

theorem pairing_bound (hG : Continuous G) (hA : Continuous A)
    (hg : Integrable g) (h2 : MemLp g 2) (t : ℝ) :
    ‖pairing G A Q H g t‖ ≤ (∫ w, ‖(𝓕 Q) w‖) * (ltwo H * ltwo g) := by
  rw [pairing]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_prod _ (integrand_integrable Q H hG hA hg t).norm, ← integral_mul_const]
  refine integral_mono_ae (integrand_integrable Q H hG hA hg t).norm.integral_prod_left
    ((𝓕 Q).integrable.norm.mul_const _) (ae_of_all _ fun w => ?_)
  simp only [integrand,norm_mul,density_norm,mul_assoc,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (translated_pair_le H (t • w) h2) (norm_nonneg _)

theorem family_zero (G : V → V) (A : V → ℝ) (x : V) :
    family G A Q H 0 x = Q (G x) * H x := by
  have h : Q (G x) = ∫ w, wave (2*π*⟪w,G x⟫) * (𝓕 Q) w := by
    have he := congrArg (fun f : 𝓢(V,ℂ) => f (G x)) (fourierInv_fourier_eq (F:=𝓢(V,ℂ)) Q)
    simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', smul_eq_mul,wave] using he.symm
  rw [h,← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  simp only [density,zero_mul,zero_smul,add_zero,wave,Complex.ofReal_zero,
    Complex.exp_zero,mul_one]
  ring

#print axioms translated_pair_le
#print axioms family_memLp
#print axioms pairing_bound
#print axioms family_zero
end Flandrin.OpposingCutoff
