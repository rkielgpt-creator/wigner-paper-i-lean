module
public import OpposingShellBall
public import OpposingShellRestore

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

variable {a b C : ℝ} {N : ℕ} {P P' F : ℤ → Symbol X}
variable {K : ℤ → X → ℂ} {T : ℤ → Operator X}

def Convolution (T : ℤ → Operator X) (K : ℤ → X → ℂ) :=
  ∀ q (g : Data X), Integrable (fun y => g y) →
    ∀ᵐ x, T q g x = ∫ y, K q (x-y) * g y

theorem pos_ae (p : Symbol X) (f : Data X) :
    ∀ᵐ x, posOp p f x = p.value x * f x := p.ae_action f

theorem complement_ae (p : Symbol X) (f : Data X) :
    ∀ᵐ x, complement (posOp p) f x = f x - p.value x * f x := by
  change ∀ᵐ x, (f - posOp p f : Data X) x = _
  filter_upwards [Lp.coeFn_sub f (posOp p f),pos_ae p f] with x hh hx
  rw [hh,Pi.sub_apply,hx]

theorem complement_bound (p : Symbol X) (f : Data X) :
    ‖complement (posOp p) f‖ ≤ 2*‖f‖ := by
  change ‖f - p.action f‖ ≤ _
  have hb := p.norm_action f
  exact (norm_sub_le _ _).trans (by linarith)

theorem Enlarged.absorb (h : Enlarged P P' M a b) (hM : 0 < M) (q : ℤ) :
    (posOp (P q)).comp (posOp (P' q)) = posOp (P q) := by
  apply ContinuousLinearMap.ext
  intro f
  rw [comp_apply]
  apply Lp.ext
  filter_upwards [pos_ae (P q) (posOp (P' q) f),pos_ae (P' q) f,pos_ae (P q) f]
    with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  by_cases hx : (P q).value x = 0
  · rw [hx,zero_mul,zero_mul]
  obtain ⟨hs,ht⟩ := h.shell _ _ hx
  have hr := radius_pos hM q
  have ha := h.lower
  have hb := h.upper
  rw [h.plateau q x (by nlinarith) (by nlinarith),one_mul]

theorem KernelDecay.integral (hk : KernelDecay M C N K)
    (h : Enlarged P P' M a b) (hM : 0 < M)
    {i q : ℤ} {x : X} (hx : (P q).value x ≠ 0)
    {g : Data X} (hg : Integrable (fun y => g y))
    (hs : ∀ᵐ y, g y ≠ 0 → y ∈ annulus M i ∧ (P' q).value y ≠ 1) :
    ‖∫ y, K q (x-y)*g y‖ ≤ (rate C a M N / edgeRadius M i q^4) * ∫ y, ‖g y‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.norm.const_mul _) ?_
  filter_upwards [hs] with y hy
  rw [norm_mul]
  by_cases h₀ : g y = 0
  · simp [h₀]
  obtain ⟨hi,hp⟩ := hy h₀
  exact mul_le_mul_of_nonneg_right
    (hk.bound hM h.lower (h.separate hM hx hp hi)) (norm_nonneg _)

theorem KernelDecay.output (hk : KernelDecay M C N K) (ht : Convolution T K)
    (h : Enlarged P P' M a b) (hM : 0 < M) (hC : 0 ≤ C)
    (hd : Module.finrank ℝ X = 4) {i q : ℤ}
    {g : Data X} (hg : Integrable (fun y => g y))
    (hs : ∀ᵐ y, g y ≠ 0 → y ∈ annulus M i ∧ (P' q).value y ≠ 1) :
    ‖posOp (P q) (T q g)‖ ≤ (rate C a M N / edgeRadius M i q^4 * ∫ y, ‖g y‖) *
      ((b*radius M q)^2*mass X) := by
  have hb := zero_le_one.trans h.upper
  have he := rate_nonneg hC h.lower hM N
  have hr := radius_pos hM q
  have hc : 0 ≤ rate C a M N / edgeRadius M i q^4 * ∫ y, ‖g y‖ :=
    mul_nonneg (div_nonneg he (by positivity)) (integral_nonneg fun _ => norm_nonneg _)
  apply ball_output hd (mul_nonneg hb hr.le) hc
  filter_upwards [ht q g hg,pos_ae (P q) (T q g)] with x hh hu
  rw [hu,hh,norm_mul]
  by_cases hx : (P q).value x = 0
  · rw [hx,norm_zero,zero_mul]
    exact mul_nonneg hc (mask_nonneg _ _)
  rw [mask_eq_one (h.shell q x hx).2,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((P q).bound x)).trans
    (hk.integral h hM hx hg hs)

end Flandrin.OpposingShell
