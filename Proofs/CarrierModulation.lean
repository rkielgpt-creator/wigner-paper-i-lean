module
public import CarrierTransfer
public import CarrierPartsBound
public import CarrierPolynomialBranch

@[expose] public section

/-! From the modulated Gaussian estimate in Lemma 3.4 to the entire
extension, and the polynomial-growth case of Theorem 3.2. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real Filter Topology Flandrin

/-- The transform estimate needed after evaluating the Gaussian matrix
entry. The constant c must work for all sufficiently large scales a.
The lower cutoff on M may depend on a. -/
def ModulationDecay (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℝ in atTop, ∀ᶠ M : ℝ in atTop,
    ∀ x : ℝ, |x| ≤ 2 → ∀ l : ℝ, |l| ≤ M/2 →
      ‖gaussianH (fun y => (momentG (√(a/M)) (f (a*y)) l : ℂ)) (a*M) x‖ ≤
        √π * exp (-c*(a*M))

theorem entire_of_modulation_decay {f : ℝ → ℝ} (hf : Continuous f)
    (hdec : ModulationDecay f) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F t = (f t : ℂ) := by
  obtain ⟨c,hc,he⟩ := hdec
  apply entire_of_moment_decay hf hc
  filter_upwards [eventually_gt_atTop 0,he] with a ha hM
  filter_upwards [eventually_gt_atTop 0,hM] with M hpos h
  intro x hx
  exact gaussianH_heightMoment_bound (f := fun y => f (a*y))
    (hf.comp (continuous_const.mul continuous_id)) (by positivity) hpos.le
    (mul_pos ha hpos) (exp_pos _).le x (h x hx)

theorem quadratic_of_modulation_decay {f : ℝ → ℝ} (hf : Continuous f)
    (hdec : ModulationDecay f) {k n : ℕ} (hk : IndexLE (subgraphForm f) k)
    {C : ℝ} (hC : 0 < C) (hg : ∀ x : ℝ, f x ≤ C * (1 + |x|) ^ n) :
    ∃ a b c : ℝ, 0 ≤ a ∧ ∀ x : ℝ, f x = a*x^2 + b*x + c := by
  obtain ⟨F,hF,he⟩ := entire_of_modulation_decay hf hdec
  have hr : ∀ t : ℝ, (F t).im = 0 := by intro t; rw [he, Complex.ofReal_im]
  have ht : (fun q : ℝ => (F q).re) = f := by funext q; rw [he,Complex.ofReal_re]
  have hk' : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k := ht.symm ▸ hk
  simpa only [he,Complex.ofReal_re] using
    (finite_index_quadratic_of_growth (n := n) hF hr hk' hC
      (by simpa only [he,Complex.ofReal_re] using hg))

#print axioms entire_of_modulation_decay
#print axioms quadratic_of_modulation_decay
end Wigner.NegativeCorrection
