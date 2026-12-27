module
public import CovGroup
public import HermitianCut
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! The two top eigenlines for the opposing shear cuts.
After a common quarter turn the extremizers are two chirps of the
vacuum. Their overlap is a product of nonzero Gaussian integrals. -/
noncomputable section
namespace Flandrin
open Complex MeasureTheory Filter
open scoped ComplexConjugate ComplexInnerProductSpace
variable {d : ℕ}

def opposingChirp (d : ℕ) (h : ℝ) (i j : Fin d) := if i = j then h else 0

def opposingVacuum (d : ℕ) (h : ℝ) : PhysicalH d :=
  chirpUnitary (opposingChirp d h) (packetLp 0)

def opposingWave (h : ℝ) (x : Fin d → ℝ) : ℂ :=
  ∏ i, Complex.exp ((I*h-1)*(x i:ℂ)^2/2)

private theorem opposing_wave_ae (d : ℕ) (h : ℝ) :
    (opposingVacuum d h : (Fin d → ℝ) → ℂ) =ᵐ[volume] opposingWave h := by
  change (chirpVec (opposingChirp d h) (packetLp 0) : (Fin d → ℝ) → ℂ) =ᵐ[volume] _
  filter_upwards [chirp_ae (opposingChirp d h) (packetLp 0), packetLp_ae (0 : Fin d → ℂ)]
    with x hx hv
  rw [hx, rawChirp, hv]
  have hsq : qB (opposingChirp d h) x = ∑ i, h * x i * x i := by
    simp [qB, opposingChirp, ite_mul]
  simp only [phI, hsq, packetVec, packetTensor, hermitePacket, Pi.zero_apply, mul_zero,
    zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    opposingWave]
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem opposing_vacuum_overlap (d : ℕ) (h : ℝ) :
    ⟪opposingVacuum d h, opposingVacuum d (-h)⟫ ≠ 0 := by
  let b : ℂ := 1 + I*h
  have hb : 0 < b.re := by simp [b, Complex.mul_re]
  have hn : b ≠ 0 := by intro he; rw [he] at hb; exact lt_irrefl 0 hb
  have he : ⟪opposingVacuum d h, opposingVacuum d (-h)⟫ =
      ∫ x : Fin d → ℝ, ∏ i, Complex.exp (-b*(x i:ℂ)^2) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [opposing_wave_ae d h, opposing_wave_ae d (-h)] with x hx hy
    rw [hx,hy]
    simp only [RCLike.inner_apply,opposingWave,map_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [← Complex.exp_conj, map_div₀, map_mul, map_sub, map_pow, map_ofNat,
      map_one, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, Complex.ofReal_neg]
    congr 1
    dsimp [b]
    ring
  rw [he]
  change (∫ x : Fin d → ℝ, _ ∂Measure.pi (fun _ : Fin d => (volume : Measure ℝ))) ≠ 0
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
    (fun (_ : Fin d) (x : ℝ) => Complex.exp (-b*(x:ℂ)^2))]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [integral_gaussian_complex hb]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hn))

private theorem opposingWave_const (h r : ℝ) :
    opposingWave h (fun _ : Fin d => r) =
      Complex.exp ((d:ℂ) * ((I*h-1)*(r:ℂ)^2/2)) := by
  simp [opposingWave, Complex.exp_natCast_mul]

theorem opposing_vacua_distinct (d : ℕ) (hd : 0 < d) {h : ℝ} (hh : 0 < h) :
    ¬ ∃ c : ℂ, opposingVacuum d h = c • opposingVacuum d (-h) := by
  rintro ⟨c,hc⟩
  have he : (opposingWave h : (Fin d → ℝ) → ℂ) =
      fun x => c * opposingWave (-h) x := by
    apply (Continuous.ae_eq_iff_eq (μ := volume)
      (by unfold opposingWave; fun_prop) (by unfold opposingWave; fun_prop)).mp
    filter_upwards [opposing_wave_ae d h, opposing_wave_ae d (-h),
      Lp.coeFn_smul c (opposingVacuum d (-h))] with x hx hy hz
    rw [← hx, hc, hz, ← hy]
    rfl
  have h0 := congrFun he (fun _ => 0)
  simp [opposingWave] at h0
  subst c
  let r := Real.sqrt (Real.pi / (d*h))
  have hr : (d:ℂ) * h * (r:ℂ)^2 = (Real.pi:ℂ) := by
    have hp : (d:ℝ)*h*r^2 = Real.pi := by
      rw [show r^2 = Real.pi / (d*h) from Real.sq_sqrt (by positivity)]
      field_simp
    exact_mod_cast hp
  have ht := congrFun he (fun _ => r)
  simp only [opposingWave_const, one_mul, Complex.ofReal_neg] at ht
  have hi : Complex.exp ((Real.pi:ℂ) * I) = 1 := by
    rw [show (Real.pi:ℂ) * I =
       (d:ℂ) * ((I * h - 1)*(r:ℂ)^2/2) - (d:ℂ) * ((I * -(h:ℂ) - 1)*(r:ℂ)^2/2) by
       rw [← hr]; ring, Complex.exp_sub, ht, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_pi_mul_I] at hi
  norm_num at hi

#print axioms opposing_vacuum_overlap
#print axioms opposing_vacua_distinct
end Flandrin
