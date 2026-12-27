module
public import CoherentAnalysis

@[expose] public section

/-! Coherent states under physical quadrature rotation and the Gaussian overlap. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

variable {h : ℝ} (hh : 0 < h)

theorem coherentState_rotation (t : ℝ) (z : ℂ) :
    oscillatorRotation hh t (coherentState hh z) =
      oscillatorPhase t 0 • coherentState hh (conj (circleMap 0 1 t) * z) := by
  let w := conj (circleMap 0 1 t) * z
  have he : circleMap 0 1 t * w = z := by
    unfold w
    rw [← mul_assoc, Complex.mul_conj']
    simp
  apply ext_inner_right ℂ
  intro u
  obtain ⟨f,rfl⟩ := (oscillatorRotation hh t).surjective u
  rw [LinearIsometryEquiv.inner_map_map, inner_smul_left]
  change coherentV hh f z = conj (oscillatorPhase t 0) * coherentV hh (oscillatorRotation hh t f) w
  rw [coherentV_rotation, he, ← mul_assoc, Complex.conj_mul', oscillatorPhase_unit]
  simp

theorem coherentState_quadrature (t : ℝ) (z : ℂ) :
    (fun x => ‖oscillatorRotation hh t (coherentState hh z) x‖^2) =ᵐ[volume]
      fun x => vacuumDensity h (x-lineProjection t z) := by
  let w := conj (circleMap 0 1 t) * z
  have hw : w.re = lineProjection t z := by
    simp [w, lineProjection, circleMap_zero, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [coherentState_rotation]
  filter_upwards [Lp.coeFn_smul (oscillatorPhase t 0) (coherentState hh w),
    coherentState_ae hh w] with x hx hy
  rw [hx, Pi.smul_apply, hy, norm_smul, oscillatorPhase_unit, one_mul, vacuumWave_norm, hw]
  rfl

theorem coherentState_ridge {j : ℝ → ℂ} (hj : Measurable j) {M : ℝ}
    (hM : ∀ x, ‖j x‖ ≤ M) (t : ℝ) (z : ℂ) :
    inner ℂ (coherentState hh z) (ridgeOperator hj hM hh t (coherentState hh z)) =
      ∫ x, j x * (vacuumDensity h (x-lineProjection t z):ℂ) := by
  rw [ridgeOperator_inner]
  apply integral_congr_ae
  filter_upwards [coherentState_quadrature hh t z] with x hx
  rw [Complex.mul_conj', ← Complex.ofReal_pow, hx]

theorem coherentV_hermite (z : ℂ) (m : ℕ) :
    coherentV hh (hermiteLp hh m) z =
      Complex.exp ((-(‖z‖^2/(4*h)):ℝ) : ℂ) * weight (coherentArg h z) m := by
  apply (coherentV_hasSum hh _ _).unique
  apply (hasSum_ite_eq m _).congr_fun
  intro n
  rw [orthonormal_iff_ite.mp (hermiteLp_orthonormal hh)]
  by_cases hn : n = m
  · subst m; simp
  · simp [hn]

private theorem weight_pair (a b : ℂ) (n : ℕ) :
    weight a n * conj (weight b n) = (a * conj b)^n / (n.factorial:ℂ) := by
  have he : (√(n.factorial:ℝ):ℂ)^2 = (n.factorial:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ n.factorial by positivity)
  rw [weight, weight, map_div₀, map_pow, Complex.conj_ofReal, div_mul_div_comm,
    ← sq, he, mul_pow]

theorem coherentV_state (w z : ℂ) :
    coherentV hh (coherentState hh w) z =
      Complex.exp ((-(‖z‖^2/(4*h)):ℝ) : ℂ) *
      Complex.exp ((-(‖w‖^2/(4*h)):ℝ) : ℂ) *
      Complex.exp (coherentArg h z * conj (coherentArg h w)) := by
  let a := coherentArg h z * conj (coherentArg h w)
  have hs : HasSum (fun n : ℕ => a^n / n.factorial) (Complex.exp a) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  apply (coherentV_hasSum hh _ _).unique
  apply (hs.mul_left _).congr_fun
  intro n
  have hi : inner ℂ (hermiteLp hh n) (coherentState hh w) =
      conj (coherentV hh (hermiteLp hh n) w) := by
    rw [coherentV, inner_conj_symm]
  unfold a
  rw [hi, coherentV_hermite, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, ← weight_pair]
  ring

theorem coherentV_overlap (w z : ℂ) :
    ‖coherentV hh (coherentState hh w) z‖ = Real.exp (-(‖z-w‖^2/(4*h))) := by
  have ht : (√(2/h):ℂ)^2 = 2/(h:ℂ) := by
    exact_mod_cast (Real.sq_sqrt (show (0:ℝ) ≤ 2/h by positivity))
  have ha : coherentArg h z * conj (coherentArg h w) =
      ((1/(2*h):ℝ):ℂ) * (conj z * w) := by
    rw [coherentArg, coherentArg, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat,
      starRingEnd_self_apply, mul_mul_mul_comm, ← sq, div_pow, ht]
    push_cast
    ring
  rw [coherentV_state, ha, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul]
  ring

theorem coherentState_norm (z : ℂ) : ‖coherentState hh z‖ = 1 := by
  have he := coherentV_overlap hh z z
  simp only [coherentV, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, neg_zero, Real.exp_zero] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)

#print axioms coherentState_rotation
#print axioms coherentState_quadrature
#print axioms coherentState_ridge
#print axioms coherentV_overlap
#print axioms coherentState_norm
end Wigner.Fock
