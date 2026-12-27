module
public import RateMonotone
public import RateCritical

@[expose] public section

/-! Exact existing rate optimizer identities for the two additional
asymptotic equivalents following Theorem 5.6 (printed pp.32--33).
All choices are of the already proved scalar optimizers, on the
original domain 0 < s < critical; no modified rate or crossing. -/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology
open scoped Topology

def diagonalOptAsymDot (s : ℝ) : ℝ :=
  if h : 0 < s ∧ s < critical then
    Classical.choose (J_opt h.1 (energy_spec h.1 h.2).1.1
      (energy_spec h.1 h.2).1.2.le)
  else 0

def crossOptAsymDot (s : ℝ) : ℝ :=
  if h : 0 < s ∧ s < critical then
    Classical.choose (C_opt h.1 (energy_spec h.1 h.2).1.1
      (energy_spec h.1 h.2).1.2.le)
  else 0

def diagonalZAsymDot (s : ℝ) : ℝ := E (diagonalOptAsymDot s)
def crossZAsymDot (s : ℝ) : ℝ := E (crossOptAsymDot s)

theorem diagonalOptAsym_spec_dot {s : ℝ} (hs : 0 < s) (hc : s < critical) :
    2*s ≤ diagonalOptAsymDot s ∧
    marginal 1 1 (diagonalOptAsymDot s) = energy s ∧
    halfJ (energy s) = diagPay (diagonalOptAsymDot s) -
      energy s*diagonalOptAsymDot s := by
  unfold diagonalOptAsymDot
  rw [dite_eq_left ⟨hs,hc⟩]
  exact Classical.choose_spec (J_opt hs (energy_spec hs hc).1.1
    (energy_spec hs hc).1.2.le)

theorem crossOptAsym_spec_dot {s : ℝ} (hs : 0 < s) (hc : s < critical) :
    s < crossOptAsymDot s ∧
    marginal (K s) (-1) (crossOptAsymDot s) = energy s ∧
    C s (energy s) = crossPay s (crossOptAsymDot s) -
      energy s*crossOptAsymDot s := by
  unfold crossOptAsymDot
  rw [dite_eq_left ⟨hs,hc⟩]
  exact Classical.choose_spec (C_opt hs (energy_spec hs hc).1.1
    (energy_spec hs hc).1.2.le)

theorem optimizerZ_asym_bounds_dot {s : ℝ} (hs : 0 < s) (hc : s < critical) :
    0 < diagonalZAsymDot s ∧ diagonalZAsymDot s < 1 ∧
    0 < crossZAsymDot s ∧ crossZAsymDot s < 1 := by
  have hp : 0 < diagonalOptAsymDot s :=
    (show 0 < 2*s by positivity).trans_le (diagonalOptAsym_spec_dot hs hc).1
  have hq : 0 < crossOptAsymDot s := hs.trans (crossOptAsym_spec_dot hs hc).1
  exact ⟨E_pos _,E_small hp,E_pos _,E_small hq⟩

theorem optimizerZ_asym_marginals_dot {s : ℝ} (hs : 0 < s) (hc : s < critical) :
    energy s = 2*diagonalZAsymDot s/(1+diagonalZAsymDot s)^2 ∧
    energy s = 2*K s*crossZAsymDot s/(1-crossZAsymDot s)^2 := by
  constructor
  · simpa [marginal,diagonalZAsymDot] using
      (diagonalOptAsym_spec_dot hs hc).2.1.symm
  · simpa [marginal,crossZAsymDot,sub_eq_add_neg] using
      (crossOptAsym_spec_dot hs hc).2.1.symm

theorem optimizerZ_asym_temp_values_dot {s : ℝ} (hs : 0 < s) (hc : s < critical) :
    halfJ (energy s) = 1/2 - energy s*(1+diagonalZAsymDot s)/2 -
      energy s*diagonalOptAsymDot s ∧
    C s (energy s) = 1-E s - energy s*(1-crossZAsymDot s)/2 -
      energy s*crossOptAsymDot s := by
  obtain ⟨hzJ,_,_,hzC⟩ := optimizerZ_asym_bounds_dot hs hc
  obtain ⟨hmJ,hmC⟩ := optimizerZ_asym_marginals_dot hs hc
  have hJden : 1+diagonalZAsymDot s ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one hzJ.le).ne'
  have hCden : 1-crossZAsymDot s ≠ 0 := (sub_pos.mpr hzC).ne'
  have hJ : diagonalZAsymDot s/(1+diagonalZAsymDot s) =
      energy s*(1+diagonalZAsymDot s)/2 := by
    rw [hmJ]
    field_simp [hJden]
  have hC : K s*crossZAsymDot s/(1-crossZAsymDot s) =
      energy s*(1-crossZAsymDot s)/2 := by
    rw [hmC]
    field_simp [hCden]
  constructor
  · rw [(diagonalOptAsym_spec_dot hs hc).2.2]
    change 1/2 - 1*diagonalZAsymDot s/(1+1*diagonalZAsymDot s) -
      energy s*diagonalOptAsymDot s = _
    simp only [one_mul]
    rw [hJ]
  · rw [(crossOptAsym_spec_dot hs hc).2.2]
    change 1-E s - K s*crossZAsymDot s/(1+(-1)*crossZAsymDot s) -
      energy s*crossOptAsymDot s = _
    rw [neg_one_mul,←sub_eq_add_neg,hC]

theorem crossing_asym_exact_dot {s : ℝ} (hs : 0 < s) (hc : s < critical) :
    E s - 1/2 = energy s *
      ((crossZAsymDot s+diagonalZAsymDot s)/2 +
        diagonalOptAsymDot s-crossOptAsymDot s) := by
  obtain ⟨hJ,hC⟩ := optimizerZ_asym_temp_values_dot hs hc
  have he := energy_zero hs hc
  unfold D at he
  rw [hC,hJ] at he
  ring_nf at he ⊢
  linarith only [he]

theorem optimizerZ_asym_log_difference_dot (s : ℝ) :
    diagonalOptAsymDot s-crossOptAsymDot s =
      log (crossZAsymDot s/diagonalZAsymDot s)/2 := by
  have hJ : diagonalZAsymDot s ≠ 0 := (E_pos _).ne'
  have hC : crossZAsymDot s ≠ 0 := (E_pos _).ne'
  rw [log_div hC hJ]
  unfold diagonalZAsymDot crossZAsymDot E
  rw [log_exp,log_exp]
  ring

theorem gamma_asym_exact_dot {s : ℝ} (hs : 0 < s) (hc : s < critical) :
    1-gamma s = energy s*(1+diagonalZAsymDot s-log (diagonalZAsymDot s)) := by
  obtain ⟨hJ,_⟩ := optimizerZ_asym_temp_values_dot hs hc
  rw [gamma,cost_eq (energy_spec hs hc).1.1.le,hJ]
  have hlog : log (diagonalZAsymDot s) = -2*diagonalOptAsymDot s := by
    unfold diagonalZAsymDot E
    rw [log_exp]
  rw [hlog]
  ring

#print axioms diagonalOptAsym_spec_dot
#print axioms crossOptAsym_spec_dot
#print axioms optimizerZ_asym_bounds_dot
#print axioms optimizerZ_asym_marginals_dot
#print axioms optimizerZ_asym_temp_values_dot
#print axioms crossing_asym_exact_dot
#print axioms optimizerZ_asym_log_difference_dot
#print axioms gamma_asym_exact_dot
end Wigner.Fock.Rate
