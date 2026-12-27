module
public import ShearSchurBound

@[expose] public section

/-! # A norm-attaining vector from the Gram phase -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace

variable {K : ℝ → ℝ → ℂ} {L : ℝ} {d : ℕ} {w : Xspace d → ℝ}

theorem phase_cancellation {f : Xspace d → ℂ} (hn : ∀ y, ‖f y‖ = 1)
    (hp : ∀ y z, gram d K y z = f y * conj (f z) * (‖gram d K y z‖ : ℂ))
    (w : Xspace d → ℝ) (y z : Xspace d) :
    conj (f y * (w y:ℂ)) * (gram d K y z * (f z * (w z:ℂ))) =
      (↑(w y * (‖gram d K y z‖ * w z)) : ℂ) := by
  have he (x : Xspace d) : f x * conj (f x) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    simp
  rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_mul]
  calc
    _ = (f y * conj (f y)) * (f z * conj (f z)) *
        (↑(w y) * (↑‖gram d K y z‖ * ↑(w z))) := by
      nth_rw 1 [hp y z]
      ring
    _ = _ := by rw [he,he,one_mul,one_mul]

theorem Weighted.witness_sq (hw : Weighted K L w) (h : Datum K L)
    {f : Xspace d → ℂ} (hn : ∀ y, ‖f y‖ = 1)
    (hp : ∀ y z, gram d K y z = f y * conj (f z) * (‖gram d K y z‖ : ℂ))
    (F : PhysicalH d) (hF : ⇑F =ᵐ[volume] fun y => f y * ↑(w y)) :
    ‖h.action F‖^2 = L^d * ‖F‖^2 := by
  have hm : ‖F‖^2 = ∫ y, w y ^ 2 := by
    rw [←physical_sq]
    apply integral_congr_ae
    filter_upwards [hF] with y hy
    rw [hy,norm_mul,hn,one_mul,Complex.norm_real,Real.norm_of_nonneg (hw.pos y).le]
  apply Complex.ofReal_injective
  rw [h.action_sq,hm,←integral_const_mul,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hF] with y hy
  calc
    _ = ∫ z, (↑(w y * (‖gram d K y z‖ * w z)) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hF] with z hz
      rw [hy,hz]
      exact phase_cancellation hn hp w y z
    _ = _ := by
      rw [integral_complex_ofReal,integral_const_mul,hw.value]
      congr 1
      ring

theorem Datum.attained (h : Datum K L) (d : ℕ) :
    ∃ F : PhysicalH d, F ≠ 0 ∧ ‖h.action F‖ = L ^ ((d:ℝ)/2) * ‖F‖ := by
  obtain ⟨w,hw⟩ := h.tensor_weight d
  obtain ⟨f,hc,hn,hp⟩ := h.tensor_phase d
  let v := fun y => f y * ↑(w y)
  have hv : Continuous v := hc.mul hw.cont.ofReal
  have he (y : Xspace d) : ‖v y‖ = w y := by
    rw [show v y = f y * ↑(w y) by rfl,norm_mul,hn,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (hw.pos y).le]
  have hm : MemLp v 2 volume := hw.mem.mono' hv.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (he y).le)
  let F : PhysicalH d := hm.toLp v
  have hF : ⇑F =ᵐ[volume] v := hm.coeFn_toLp
  refine ⟨F,?_,?_⟩
  · intro hz
    rw [hz] at hF
    have hz' : v =ᵐ[volume] (0 : Xspace d → ℂ) :=
      hF.symm.trans (Lp.coeFn_zero ℂ 2 volume)
    obtain ⟨y,hy⟩ := hz'.exists
    exact (hw.pos y).ne' (by rw [←he,hy,Pi.zero_apply,norm_zero])
  · have := h.pos
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ (0:ℕ))).mp
    rw [mul_pow,half_exponent h.pos]
    exact hw.witness_sq h hn hp F hF

#print axioms Datum.attained
end Flandrin.ShearSchur
