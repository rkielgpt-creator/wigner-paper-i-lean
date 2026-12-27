module
public import OpposingTemporalSeparation

@[expose] public section

/-!
First bound of Lemma 6.2, in a form using ordinary derivatives and an
inverse-Lipschitz inequality for the gradient in the two physical variables.
All amplitudes in the hypotheses are the original amplitude H. There are no
assumptions about a normal form, an asymptotic expansion, a critical point,
or the integral of any subregion.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped Interval
attribute [local instance] Measure.Subtype.measureSpace

structure Physical (a b c d z₀ z₁ R D C L p ρ : ℝ)
    (Θ : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℂ) : Prop where
  input : a ≤ b
  output : c ≤ d
  time : z₀ ≤ z₁
  frequency : 1 ≤ R
  phase : 0 ≤ D
  amp : 0 ≤ C
  scale : 1 ≤ p
  large : p^3 ≤ L
  energyPos : 0 < ρ
  energyLe : ρ ≤ 1
  continuousPhase : Continuous (fun q : ℝ × ℝ × ℝ => Θ q.1 q.2.1 q.2.2)
  continuousAmp : Continuous (fun q : ℝ × ℝ × ℝ => H q.1 q.2.1 q.2.2)
  support : ∀ w ∈ Icc a b, Function.support (entry H w) ⊆ box c d z₀ z₁
  tail : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], tailPhase c d R D (Θ z w)
  derivatives : ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], amplitude c d C p (H z w)

variable {a b c d z₀ z₁ R D C L p ρ K B : ℝ}
    {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

theorem Physical.positive (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H) : 0 < L :=
  lt_of_lt_of_le zero_lt_one (root_scale h.scale h.large).1

theorem Physical.transfer (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H)
    (f : energy a b) {V k : ℝ}
    (ht : MemLp (applyKernel (transformed c d z₀ z₁ L ρ Θ H) f) 2 ∧
      ltwo (applyKernel (transformed c d z₀ z₁ L ρ Θ H) f) ≤ V*k*‖f‖) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
      ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤ V/√(2*π)*k*‖f‖ := by
  have hs : ∀ t ∉ Icc c d, ∀ w ∈ Icc a b, ∀ z ∈ [[z₀,z₁]], H z w t = 0 := by
    intro t ht w hw z _
    by_contra hn
    exact ht (h.support w hw (show (z,t) ∈ Function.support (entry H w) from hn)).2
  obtain ⟨hi,he⟩ := kernel_angular_norm h.positive
    (original_continuous h.continuousPhase h.continuousAmp) (original_support hs)
    (original_transform h.output h.time h.continuousPhase h.continuousAmp hs) f ht.1
  refine ⟨hi,?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (√(2*π)),← he]
  exact ht.2

def tailCost (c d z₀ z₁ D C : ℝ) := oscCost c d (1/2) D C * |z₁-z₀|

theorem Physical.tail_nonneg (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H) :
    0 ≤ tailCost c d z₀ z₁ D C :=
  mul_nonneg (oscCost_nonneg _ _ _ _ h.amp) (abs_nonneg _)

theorem Physical.far (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H)
    {x w : ℝ} (hx : R < |x|) (hw : w ∈ Icc a b) :
    ‖transformed c d z₀ z₁ L ρ Θ H x w‖ ≤ tailCost c d z₀ z₁ D C * (ρ*p^2/√L) / |x|^2 :=
  tail_bound h.frequency h.phase h.amp h.scale h.positive hx h.energyPos.le
    (h.tail w hw) (h.derivatives w hw)

theorem Physical.near (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H)
    (hK : 0 ≤ K) (hB : 1 ≤ B) {x w : ℝ} (hw : w ∈ Icc a b)
    (hP : regular (box c d z₀ z₁) B 4 (phi Θ x w))
    (hg : separation (box c d z₀ z₁) K (phi Θ x w))
    (hA : Jet (box c d z₀ z₁) p 4 C (entry H w)) :
    ‖transformed c d z₀ z₁ L ρ Θ H x w‖ ≤ stationaryCost (1+2*K) B 4*C*(√L*ρ) := by
  have hs := box.compact c d z₀ z₁
  obtain ⟨y,hy⟩ := hg.center hK hP hs ⟨(z₀,c),⟨le_rfl,h.time⟩,le_rfl,h.output⟩
  have hnear := centered_zero_order (by positivity) hB h.amp h.scale h.large hs hP hy
    hA (h.support w hw) 0
  rw [transformed_identity h.positive.le h.output h.time hP.1.continuous hA.cont
    (h.support w hw) y 0,norm_mul,norm_mul,norm_wave,mul_one,Complex.norm_of_nonneg
      (mul_nonneg (sqrt_nonneg _) h.energyPos.le),mul_comm]
  exact mul_le_mul_of_nonneg_right hnear (mul_nonneg (sqrt_nonneg _) h.energyPos.le)

theorem direct_crude (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H)
    (hK : 0 ≤ K) (hB : 1 ≤ B)
    (hP : ∀ x, |x| ≤ R → ∀ w ∈ Icc a b, regular (box c d z₀ z₁) B 4 (phi Θ x w))
    (hg : ∀ x, |x| ≤ R → ∀ w ∈ Icc a b, separation (box c d z₀ z₁) K (phi Θ x w))
    (hA : ∀ w ∈ Icc a b, Jet (box c d z₀ z₁) p 4 C (entry H w))
    (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ Θ H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ Θ H) f) ≤
      (profileCost a b R * (tailCost c d z₀ z₁ D C + stationaryCost (1+2*K) B 4*C) /
        √(2*π)) * (√L*ρ) * ‖f‖ := by
  have hT := h.tail_nonneg
  have hN := mul_nonneg (stationaryCost.nonneg (zero_le_one.trans hB) (1+2*K) 4) h.amp
  have hρ := h.energyPos
  have hS : 0 ≤ √L*ρ := by positivity
  have hF : profile a b R ((tailCost c d z₀ z₁ D C + stationaryCost (1+2*K) B 4*C)*(√L*ρ))
      (transformed c d z₀ z₁ L ρ Θ H) := by
    intro x w hw
    constructor
    · intro hx
      exact (h.near hK hB hw (hP x hx w hw) (hg x hx w hw) (hA w hw)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hT) hS)
    · intro hx
      refine (h.far hx hw).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      exact (mul_le_mul_of_nonneg_left
        (Flandrin.OpposingSaddle.expansion_error h.scale h.large hρ.le h.energyLe).2 hT).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) hS)
  apply h.transfer f
  obtain ⟨hi,hf⟩ := hF.bound h.input h.frequency (by positivity)
    (transformed_continuous h.continuousPhase h.continuousAmp) f
  exact ⟨hi,by rwa [mul_assoc (profileCost a b R)]⟩

#print axioms direct_crude
end Flandrin.OpposingTemporal.Stationary
