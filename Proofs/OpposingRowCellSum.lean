module
public import OpposingAllRows

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Real
open scoped InnerProductSpace Topology SchwartzMap ContDiff

/-- Harmonic decay at fixed mode, with the small, large and transition regimes kept separate. -/
def rowModeDecay (ν r q μ : ℝ) (n : ℕ) : ℝ :=
  if (n:ℝ)/μ ≤ ν then (Real.sqrt μ)⁻¹ + (q^2/μ)^2
  else if μ ≤ (n:ℝ) ∧ μ/(n:ℝ) ≤ r then (q^2/μ)^2 else 1

theorem row_half_detuning {R : ℝ} (s : Finset ℕ) (hs : ∀ k ∈ s, (2:ℝ)^k ≤ R) :
    (∑ k ∈ s, (Real.sqrt (R*unequalEta k))⁻¹) ≤ (1-(Real.sqrt 2)⁻¹)⁻¹ := by
  rcases s.eq_empty_or_nonempty with h | h
  · simpa only [h,Finset.sum_empty] using radial_half_power_sum ∅
  let m := s.max' h
  have hm (k) (hk : k ∈ s) : k ≤ m := Finset.le_max' _ _ hk
  refine le_trans ?_ (radial_half_power_sum (s.image fun k => m-k))
  refine Finset.sum_le_sum_of_injOn (fun k => m-k) ?_ (by rfl) ?_ (by aesop)
  · intro i hi j hj hij
    have hi' := hm i hi
    have hj' := hm j hj
    change m-i = m-j at hij
    omega
  · intro i hi
    have hu := unequalQ_one_le (m-i)
    apply inv_anti₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hu))
    apply Real.sqrt_le_sqrt
    rw [unequalQ,unequalEta,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add,
      Nat.sub_add_cancel (hm i hi)]
    exact hs m (s.max'_mem h)

theorem row_transition_count {ν r S x : ℝ} {w : ℕ} (hν : 0 < ν) (hr : 0 < r)
    (hx : 0 < x) (hw : 1/(ν*r) < (2:ℝ)^w)
    (s : Finset ℕ) (hs : ∀ k ∈ s, ν*(S*unequalEta k) ≤ x ∧ r*x ≤ S*unequalEta k) :
    (∑ _k ∈ s, (1:ℝ)) ≤ w := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  let m := s.min' h
  have hm (k) (hk : k ∈ s) : m ≤ k := Finset.min'_le _ _ hk
  have hp (k) (hk : k ∈ s) : k-m < w := by
    by_contra! hh
    have hbad := hw.trans_le (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh)
    have hμ : S*unequalEta m = 2^(k-m)*(S*unequalEta k) := by
      rw [unequalEta,unequalEta]
      conv_rhs => arg 2; arg 2; rhs; rw [← Nat.sub_add_cancel (hm k hk),pow_add]
      field_simp
    have hfirst := (hs m (s.min'_mem h)).1
    rw [hμ] at hfirst
    have hl := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hs k hk).2
      (show 0 ≤ (2:ℝ)^(k-m) by positivity)) hν.le).trans hfirst
    have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < ν*r)).mp hbad) hx
    linarith only [ht,hl]
  calc
    _ ≤ ∑ _k ∈ Finset.range w, (1:ℝ) := by
      refine Finset.sum_le_sum_of_injOn (fun k => k-m) ?_ ?_ (fun _ _ => le_rfl) (by intros; norm_num)
      · intro i hi j hj hij
        have hi' := hm i hi
        have hj' := hm j hj
        change i-m = j-m at hij
        omega
      · intro k hk
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (hp i hi)
    _ = w := by simp

#print axioms row_half_detuning
#print axioms row_transition_count
end Wigner.Opposing.Tube
