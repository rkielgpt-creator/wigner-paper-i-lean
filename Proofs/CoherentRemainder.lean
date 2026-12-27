module
public import CoherentBlurError
public import CoherentStates

@[expose] public section

/-! Polynomial-growth line remainders on actual coherent states, and transfer of
Schwartz-test cancellation to a norm estimate on the averaged column. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate SchwartzMap

variable {h : ℝ} (hh : 0 < h) {A : ℝ} {l : ℕ} {r : ℝ → ℂ}

/-- The rotated coherent state multiplied by the unbounded remainder is
a physical wave with its explicit Gaussian moment bound. -/
theorem coherent_quadrature_remainder (t : ℝ) (z : ℂ) (hr : Measurable r) (hA : 0 ≤ A)
    (hrem : ∀ x, ‖r x‖ ≤ A * |x - lineProjection t z| ^ l) :
    ∃ u : WaveSpace, (⇑u =ᵐ[volume] fun x => r x * oscillatorRotation hh t (coherentState hh z) x) ∧
      ‖u‖ ≤ A * (√(h * l)) ^ l := by
  let s := lineProjection t z
  let v := oscillatorRotation hh t (coherentState hh z)
  let F := fun x => r x * v x
  let G := fun x : ℝ => x^(2*l) * heat h x
  have hi : Integrable (fun x => A^2 * G (x-s)) :=
    ((heat_moment_integrable hh (2*l)).comp_sub_right s).const_mul _
  have hb : ∀ᵐ x, ‖F x‖^2 ≤ A^2 * G (x-s) := by
    filter_upwards [coherentState_quadrature hh t z] with x hx
    change ‖v x‖^2 = vacuumDensity h (x-s) at hx
    rw [← heat_eq_vacuumDensity] at hx
    change ‖r x * v x‖^2 ≤ _
    rw [norm_mul, mul_pow, hx]
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hrem x) 2) (heat_pos hh (x-s)).le).trans_eq ?_
    change (A * |x-s| ^ l)^2 * heat h (x-s) = A^2 * ((x-s)^(2*l) * heat h (x-s))
    rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul, sq_abs, ← pow_mul, mul_assoc]
  have hm : AEStronglyMeasurable F volume :=
    hr.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
  have hiF : Integrable (fun x => ‖F x‖^2) := by
    refine hi.mono' (by simp only [sq]; exact hm.norm.mul hm.norm) ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb
  have hF := (memLp_two_iff_integrable_sq_norm hm).mpr hiF
  refine ⟨hF.toLp F, hF.coeFn_toLp, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  calc
    _ = ∫ x, ‖F x‖^2 := by
      rw [← wave_mass]
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
    _ ≤ ∫ x, A^2 * G (x-s) := integral_mono_ae hiF hi hb
    _ = A^2 * ∫ x, G x := by rw [integral_const_mul, integral_sub_right_eq_self G s]
    _ ≤ A^2 * (h * l)^l := mul_le_mul_of_nonneg_left (heat_even_moment_le hh l) (sq_nonneg _)
    _ = _ := by rw [mul_pow A, ← pow_mul, mul_comm l 2, pow_mul, Real.sq_sqrt (by positivity)]

/-- Cauchy-Schwarz in the physical quadrature. This includes absolute integrability
for pairing the unbounded error with an arbitrary wave. -/
theorem coherent_quadrature_pair_bound (t : ℝ) (z : ℂ) (g : WaveSpace)
    (hr : Measurable r) (hA : 0 ≤ A)
    (hrem : ∀ x, ‖r x‖ ≤ A * |x - lineProjection t z| ^ l) :
    let F := fun x => r x * (oscillatorRotation hh t (coherentState hh z) x *
      conj (oscillatorRotation hh t g x))
    Integrable F ∧ ‖∫ x, F x‖ ≤ A * (√(h * l)) ^ l * ‖g‖ := by
  intro F
  obtain ⟨u,hu,hn⟩ := coherent_quadrature_remainder hh t z hr hA hrem
  have he : F =ᵐ[volume] fun x => inner ℂ (oscillatorRotation hh t g x) (u x) := by
    filter_upwards [hu] with x hx
    rw [RCLike.inner_apply, hx, mul_assoc]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (oscillatorRotation hh t g) u).congr he.symm, ?_⟩
  rw [integral_congr_ae he, ← L2.inner_def]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, mul_comm ‖g‖]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

#print axioms coherent_quadrature_remainder
#print axioms coherent_quadrature_pair_bound

private theorem column_norm_of_schwartz {u : WaveSpace} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ g : 𝓢(ℝ, ℂ), ‖inner ℂ (g.toLp 2) u‖ ≤ C * ‖g.toLp 2 (volume : Measure ℝ)‖) :
    ‖u‖ ≤ C := by
  by_cases hu : u = 0
  · simpa only [hu, norm_zero] using hC
  obtain ⟨g,hg⟩ := schwartz_sequence u
  have ht : ‖inner ℂ u u‖ ≤ C * ‖u‖ :=
    le_of_tendsto_of_tendsto (hg.inner tendsto_const_nhds).norm (hg.norm.const_mul C)
      (Eventually.of_forall fun n => hb (g n))
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    sq] at ht
  exact le_of_mul_le_mul_right ht (norm_pos_iff.mpr hu)

variable {j : ℝ × ℝ → ℝ} {M : ℝ} (hj : Measurable j) (hb : ∀ p, |j p| ≤ M)

/-- The Taylor polynomial need only cancel weakly against Schwartz tests.
The error bound uses the actual bounded physical operator on the coherent state. -/
theorem ovalCorrection_column_le_of_cancel (z : ℂ) (P : ℝ × ℝ → ℂ)
    (hP : ∀ t, Measurable (fun x => P (t,x))) (hA : 0 ≤ A)
    (hrem : ∀ t x, ‖(j (t,x) : ℂ) - P (t,x)‖ ≤ A * |x - lineProjection t z| ^ l)
    (hcancel : ∀ g : 𝓢(ℝ, ℂ),
      let F := fun t => ∫ x, P (t,x) * (oscillatorRotation hh t (coherentState hh z) x *
        conj (oscillatorRotation hh t (g.toLp 2) x))
      IntegrableOn F (Ioo (-π) π) ∧ (∫ t in Ioo (-π) π, F t) = 0) :
    ‖ovalCorrection hh hj hb (coherentState hh z)‖ ≤ A * (√(h*l)) ^ l := by
  apply column_norm_of_schwartz (by positivity)
  intro g
  let f := coherentState hh z
  let v : WaveSpace := g.toLp 2
  let w := Complex.ofReal ∘ j
  have hw : Measurable w := Complex.continuous_ofReal.measurable.comp hj
  have hwM (p) : ‖w p‖ ≤ M := by
    simpa only [w, Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hb p
  let U := fun t x => oscillatorRotation hh t f x * conj (oscillatorRotation hh t v x)
  let D := fun t => inner ℂ v (directionOp hw hwM hh t f)
  let F := fun t => ∫ x, P (t,x) * U t x
  let C := A * (√(h*l)) ^ l * ‖v‖
  have hiD : IntegrableOn D (Ioo (-π) π) := direction_integrable hw hwM hh f v
  have hc : IntegrableOn F (Ioo (-π) π) ∧ (∫ t in Ioo (-π) π, F t) = 0 := hcancel g
  have hpt (t : ℝ) : ‖D t - F t‖ ≤ C := by
    let r := fun x => w (t,x) - P (t,x)
    have hr : Measurable r := (hw.comp (measurable_const.prodMk measurable_id)).sub (hP t)
    obtain ⟨hiR,hR⟩ := coherent_quadrature_pair_bound hh t z v hr hA (hrem t)
    have he : F t = D t - (∫ x, r x * U t x) := by
      unfold D
      rw [directionOp, ridgeOperator_inner, ← integral_sub
        (direction_product_integrable hw hwM t (oscillatorRotation hh t f)
          (oscillatorRotation hh t v)) hiR]
      apply integral_congr_ae
      filter_upwards with x
      change P (t,x) * U t x = w (t,x) * U t x - (w (t,x) - P (t,x)) * U t x
      rw [sub_mul, sub_sub_cancel]
    rw [he, sub_sub_cancel]
    exact hR
  change ‖inner ℂ v (averageOp hw hwM hh f)‖ ≤ C
  rw [averageOp_inner]
  change ‖(2 * (π:ℂ))⁻¹ * ∫ t in Ioo (-π) π, D t‖ ≤ C
  have hD : (∫ t in Ioo (-π) π, D t) = ∫ t in Ioo (-π) π, D t - F t := by
    rw [integral_sub hiD hc.1, hc.2, sub_zero]
  rw [hD, norm_mul, norm_inv, show (2 * (π:ℂ)) = ↑(2*π:ℝ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]
  have hi : IntegrableOn (fun _ => C) (Ioo (-π) π) := integrableOn_const
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi (Eventually.of_forall hpt))
      (by positivity : 0 ≤ (2*π)⁻¹)).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos]),
    smul_eq_mul, show π - -π = 2*π by ring, inv_mul_cancel_left₀ (by positivity)]

#print axioms ovalCorrection_column_le_of_cancel
end Wigner.Oval
