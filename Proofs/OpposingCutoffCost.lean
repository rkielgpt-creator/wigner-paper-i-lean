module
public import OpposingCutoffIntegral

@[expose] public section

/-!
Paper I supplement, Lemma 6.3. The amplitude cost is a finite sum of
L² norms of ordered coordinate derivatives through order N. Expanding
its recursion repeats each ordered k-th derivative binom(N,k) times.
The symbol cost depends on the cutoff and Hessian bound, not on the
support size of the amplitude or the lower-order phase coefficients.
-/
noncomputable section
namespace Flandrin.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

def flatOn (G : V → V) (Q H : 𝓢(V,ℂ)) (c : ℂ) : Prop :=
  ∀ x ∈ tsupport (H : V → ℂ), (Q : V → ℂ) =ᶠ[𝓝 (G x)] (fun _ => c)

variable {G : V → V} {Q H : 𝓢(V,ℂ)} {c : ℂ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem flatOn.translated (h : flatOn G Q H c) (v : V) :
    flatOn G (moment v Q) (∂_{v} H) 0 :=
  fun x hx => moment_local_zero (h x (SchwartzMap.tsupport_lineDerivOp_subset v H hx)) v

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem flatOn.quadratic (h : flatOn G Q H c) (v w : V) :
    flatOn G (moment v (moment w Q)) H 0 :=
  fun x hx => moment_local_zero (moment_local_zero (h x hx) w) v

theorem flatOn.initial (h : flatOn G Q H c) (A : V → ℝ) (x : V) :
    family G A Q H 0 x = c * H x := by
  rw [family_zero]
  by_cases hx : H x = 0
  · rw [hx, mul_zero, mul_zero]
  · rw [(h x (subset_tsupport _ hx)).eq_of_nhds]

theorem flatOn.pairing_zero (h : flatOn G Q H 0) {A : V → ℝ} {g : V → ℂ}
    (hG : Continuous G) (hA : Continuous A) (hg : Integrable g) :
    pairing G A Q H g 0 = 0 := by
  rw [pairing_eq Q H hG hA hg]
  simp only [h.initial, zero_mul, integral_zero]

variable (b : OrthonormalBasis ι ℝ V)

def jet : ℕ → 𝓢(V,ℂ) → ℝ :=
  Nat.rec (motive := fun _ => 𝓢(V,ℂ) → ℝ) (fun H => ltwo H)
    (fun _ f H => f H + ∑ i, f (∂_{b i} H))

def cost (B : ℝ) : ℕ → 𝓢(V,ℂ) → ℝ :=
  Nat.rec (motive := fun _ => 𝓢(V,ℂ) → ℝ) (fun Q => 2 * ∫ w, ‖(𝓕 Q) w‖)
    (fun _ f Q => (∑ i, f (moment (b i) Q)) +
      ∑ i : ι × ι, B * f (moment (b i.1) (moment (b i.2) Q)))

theorem jet_zero (H : 𝓢(V,ℂ)) : jet b 0 H = ltwo H := rfl

theorem jet_succ (n : ℕ) (H : 𝓢(V,ℂ)) :
    jet b (n + 1) H = jet b n H + ∑ i, jet b n (∂_{b i} H) := rfl

theorem cost_zero (B : ℝ) (Q : 𝓢(V,ℂ)) :
    cost b B 0 Q = 2 * ∫ w, ‖(𝓕 Q) w‖ := rfl

theorem cost_succ (B : ℝ) (n : ℕ) (Q : 𝓢(V,ℂ)) :
    cost b B (n + 1) Q = (∑ i, cost b B n (moment (b i) Q)) +
      ∑ i : ι × ι, B * cost b B n (moment (b i.1) (moment (b i.2) Q)) := rfl

theorem jet_nonneg (n : ℕ) (H : 𝓢(V,ℂ)) : 0 ≤ jet b n H := by
  induction n generalizing H with
  | zero => exact ltwo_nonneg _
  | succ n ih =>
    rw [jet_succ]
    exact add_nonneg (ih H) (Finset.sum_nonneg fun _ _ => ih _)

theorem cost_nonneg {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (Q : 𝓢(V,ℂ)) : 0 ≤ cost b B n Q := by
  induction n generalizing Q with
  | zero =>
    rw [cost_zero]
    exact mul_nonneg (by norm_num) (integral_nonneg (fun _ => norm_nonneg _))
  | succ n ih =>
    rw [cost_succ]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => ih _)
      (Finset.sum_nonneg fun _ _ => mul_nonneg hB (ih _))

theorem jet_le (n : ℕ) (H : 𝓢(V,ℂ)) : jet b n H ≤ jet b (n + 1) H := by
  rw [jet_succ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => jet_nonneg b n _)

theorem jet_deriv_le (n : ℕ) (H : 𝓢(V,ℂ)) (i : ι) :
    jet b n (∂_{b i} H) ≤ jet b (n + 1) H := by
  rw [jet_succ]
  exact (Finset.single_le_sum (f := fun i => jet b n (∂_{b i} H))
    (fun i _ => jet_nonneg b n _) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left (jet_nonneg b n _))

#print axioms flatOn.initial
#print axioms flatOn.pairing_zero
#print axioms jet_nonneg
#print axioms cost_nonneg
end Flandrin.OpposingCutoff
