module
public import PacketGaussian

@[expose] public section

/-!
# From the oscillatory integral to the planar Hermite coefficient

Cauchy projections on two unit circles commute with the y integration by
the explicit Gaussian bound.  This extracts every pair of Hermite indices.
-/

noncomputable section
namespace Wigner.Fock

open Real Complex MeasureTheory
open scoped ComplexConjugate

def halfKernel (h q p : ℝ) (m : ℕ) (u : ℂ) (y : ℝ) : ℂ :=
  oscillation h p y * packet h (q+y/2) u * coeff (packet h (q-y/2)) m

def rawKernel (h q p : ℝ) (n m : ℕ) (y : ℝ) : ℂ :=
  oscillation h p y * coeff (packet h (q+y/2)) n * coeff (packet h (q-y/2)) m

theorem first_projection (h q p : ℝ) (m : ℕ) (u : ℂ) (y : ℝ) :
    project m (fun v => kernel h q p u v y) = halfKernel h q p m u y := by
  unfold halfKernel kernel
  rw [project_mul, project_coeff (packet_entire h _)]

theorem second_projection (h q p : ℝ) (n m : ℕ) (y : ℝ) :
    project n (fun u => halfKernel h q p m u y) = rawKernel h q p n m y := by
  unfold halfKernel rawKernel
  simp_rw [mul_right_comm (oscillation h p y) _ (coeff (packet h (q-y/2)) m)]
  rw [project_mul, project_coeff (packet_entire h _)]

theorem half_bound {h : ℝ} (hh : 0 < h) (q p : ℝ) (m : ℕ) {u : ℂ}
    (hu : ‖u‖ = 1) (y : ℝ) : ‖halfKernel h q p m u y‖ ≤ bound h y := by
  rw [← first_projection]
  apply project_bound _ (fun v hv => kernel_bound hh q p hu hv y)
  unfold kernel packet
  fun_prop

theorem raw_integrable {h : ℝ} (hh : 0 < h) (q p : ℝ) (n m : ℕ) :
    Integrable (rawKernel h q p n m) := by
  have hc := packet_coeff_continuous h
  have hc₁ := (hc n).comp (show Continuous (fun y : ℝ => q+y/2) by fun_prop)
  have hc₂ := (hc m).comp (show Continuous (fun y : ℝ => q-y/2) by fun_prop)
  have hc₃ : Continuous (oscillation h p) := by unfold oscillation; fun_prop
  apply (bound_integrable hh).mono' ((hc₃.mul hc₁).mul hc₂).aestronglyMeasurable
  filter_upwards with y
  change ‖rawKernel h q p n m y‖ ≤ bound h y
  rw [← second_projection]
  apply project_bound _ (fun u hu => half_bound hh q p m hu y)
  exact ((continuous_const (y := oscillation h p y)).mul
    (packet_entire h (q+y/2)).continuous).mul (continuous_const (y := coeff (packet h (q-y/2)) m))

theorem projection_swap {h : ℝ} (hh : 0 < h) (q p : ℝ) (n m : ℕ) :
    (∫ y, rawKernel h q p n m y) =
      project n (fun u => project m (fun v => ∫ y, kernel h q p u v y)) := by
  have hc : Continuous (Function.uncurry (halfKernel h q p m)) := by
    have hc₁ := (packet_coeff_continuous h m).comp
      (show Continuous (fun z : ℂ × ℝ => q-z.2/2) by fun_prop)
    apply Continuous.mul _ hc₁
    unfold oscillation packet
    fun_prop
  have h₁ := project_integral hc (bound_integrable hh) (fun _ hu => half_bound hh q p m hu) n
  simp_rw [second_projection] at h₁
  rw [← h₁]
  apply circleAverage_congr_sphere
  intro u hu
  have hn : ‖u‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hu
  have hc₂ : Continuous (Function.uncurry (kernel h q p u)) := by
    unfold Function.uncurry kernel oscillation packet
    fun_prop
  have h₂ := project_integral hc₂ (bound_integrable hh)
    (fun _ hv => kernel_bound hh q p hn hv) m
  simp_rw [first_projection] at h₂
  dsimp only
  rw [h₂]

theorem raw_integral {h : ℝ} (hh : 0 < h) (q p : ℝ) (n m : ℕ) :
    (∫ y, rawKernel h q p n m y) =
    (2 * (√(π*h):ℂ) / m.factorial) * coeff (column (phase h (coordinate q p)) m) n := by
  rw [projection_swap hh]
  have h₁ (u : ℂ) : project m (fun v => ∫ y, kernel h q p u v y) =
      (2 * (√(π*h):ℂ) / m.factorial) * column (phase h (coordinate q p)) m u := by
    simp_rw [packet_integral hh]
    rw [project_mul, project_linear_exp, column]
    ring
  simp_rw [h₁]
  rw [project_mul, project_coeff (column_entire _ _)]

/-- The literal oscillatory integral, linear in the first input. -/
def wigner (h : ℝ) (f g : ℝ → ℂ) (q p : ℝ) : ℂ :=
  (2 * (π:ℂ) * h)⁻¹ *
    ∫ y : ℝ, oscillation h p y * f (q + y/2) * conj (g (q - y/2))

theorem integrand_eq (h q p : ℝ) (n m : ℕ) (y : ℝ) :
    oscillation h p y * hermite h n (q+y/2) * conj (hermite h m (q-y/2)) =
      (((√(n.factorial : ℝ) / √(√(π*h)) : ℝ) : ℂ) *
        ((√(m.factorial : ℝ) / √(√(π*h)) : ℝ) : ℂ)) * rawKernel h q p n m y := by
  rw [hermite_real, hermite, hermite, rawKernel]
  ring

theorem wigner_integrable {h : ℝ} (hh : 0 < h) (q p : ℝ) (n m : ℕ) :
    Integrable (fun y : ℝ =>
      oscillation h p y * hermite h n (q+y/2) * conj (hermite h m (q-y/2))) := by
  simp_rw [integrand_eq]
  exact (raw_integrable hh q p n m).const_mul _

theorem wigner_eq_cross {h : ℝ} (hh : 0 < h) (q p : ℝ) (n m : ℕ) :
    wigner h (hermite h n) (hermite h m) q p = cross h (coordinate q p) n m := by
  unfold wigner cross
  simp_rw [integrand_eq]
  rw [integral_const_mul, raw_integral hh]
  have hs : (√(√(π*h)) : ℂ) ^ 2 = (√(π*h) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sqrt_nonneg (π*h))
  have hm : (√(m.factorial : ℝ) : ℂ) ^ 2 = (m.factorial : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ m.factorial by positivity)
  have h₁ : (√(√(π*h)) : ℂ) ≠ 0 := by
    exact_mod_cast (show √(√(π*h)) ≠ 0 by positivity)
  have h₂ : (√(m.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show √(m.factorial : ℝ) ≠ 0 by positivity)
  have h₃ : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h₄ : (h:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  push_cast
  rw [← hm, ← hs]
  field_simp

#print axioms wigner_integrable
#print axioms wigner_eq_cross

end Wigner.Fock
