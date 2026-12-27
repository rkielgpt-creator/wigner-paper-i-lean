module
public import OpposingTemporalMovingBounds

@[expose] public section

/-!
A continuous cutoff in the Fourier frequency retains the exact centered
integral at bounded frequencies. Its complement is supported where the
two integrations by parts in the output energy apply. No differentiability
of the cutoff in the frequency is used.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped Interval

def band (R : ℝ) := Icc (-(R+1)) (R+1)
def taper (R x : ℝ) := min 1 (max 0 (R+1-|x|))

theorem taper.cont (R : ℝ) : Continuous (taper R) := by unfold taper; fun_prop

theorem taper.range (R x : ℝ) : 0 ≤ taper R x ∧ taper R x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem taper.inner {R x : ℝ} (hx : |x| ≤ R) : taper R x = 1 :=
  min_eq_left (le_max_of_le_right (by linarith only [hx]))

theorem taper.outer {R x : ℝ} (hx : x ∉ band R) : taper R x = 0 := by
  have hh : R+1 < |x| := lt_of_not_ge (fun he => hx (abs_le.mp he))
  rw [taper,max_eq_left (sub_nonpos.mpr hh.le),min_eq_right zero_le_one]

theorem taper.norm (R x : ℝ) : ‖(↑(taper R x):ℂ)‖ ≤ 1 := by
  rw [Complex.norm_of_nonneg (range R x).1]
  exact (range R x).2

theorem taper.error (R x : ℝ) : ‖1 - (↑(taper R x):ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_of_nonneg (sub_nonneg.mpr (range R x).2)]
  exact sub_le_self _ (range R x).1

variable {a b c d z₀ z₁ R D C L p ρ K B G : ℝ}
    {Θ : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ} {J : ℝ → ℝ → ℂ}

theorem amplitude_scaled {A : ℝ → ℂ} (ha : amplitude a b C p A)
    {k : ℂ} (hk : ‖k‖ ≤ 1) : amplitude a b C p (fun w => k*A w) := by
  obtain ⟨U,V,hA,hU,hc,h₁,h₂,h₃,h₄,hn⟩ := ha
  have hs (z : ℂ) : ‖k*z‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hk
  exact ⟨fun w => k*U w,fun w => k*V w,fun w hw => (hA w hw).const_mul k,
    fun w hw => (hU w hw).const_mul k,continuousOn_const.mul hc,
    by simp [h₁],by simp [h₂],by simp [h₃],by simp [h₄],fun w hw =>
    ⟨(hs _).trans (hn w hw).1,(hs _).trans (hn w hw).2.1,(hs _).trans (hn w hw).2.2⟩⟩

theorem Physical.complement (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H)
    (he : ∀ x w, J x w = (taper R x:ℂ)*transformed c d z₀ z₁ L ρ Θ H x w) :
    Continuous (Function.uncurry J) ∧
      profile a b R (tailCost c d z₀ z₁ D C*(ρ*p^2/√L))
        (transformed c d z₀ z₁ L ρ Θ H-J) := by
  constructor
  · rw [show Function.uncurry J = fun q : ℝ × ℝ =>
        (taper R q.1:ℂ)*transformed c d z₀ z₁ L ρ Θ H q.1 q.2 from funext fun q => he _ _]
    exact ((taper.cont R).comp continuous_fst).ofReal.mul
      (transformed_continuous h.continuousPhase h.continuousAmp)
  · intro x w hw
    simp only [Pi.sub_apply,he]
    constructor
    · intro hx
      rw [taper.inner hx,Complex.ofReal_one,one_mul,sub_self,norm_zero]
      have ht := h.tail_nonneg
      have hρ := h.energyPos
      positivity
    · intro hx
      rw [← one_sub_mul,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (taper.error R x)).trans (h.far hx hw)

def retained (R L : ℝ) (Θ : ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℂ)
    (y : ℝ → ℝ → Plane) (Ψ : ℝ → ℝ → ℝ) (x w : ℝ) :=
  (taper R x : ℂ) * centeredFamily L (phi Θ x) (entry H) (y x) (Ψ x) w

variable {y : ℝ → ℝ → Plane} {Ψ : ℝ → ℝ → ℝ}

theorem retained.vanish {x : ℝ} (hx : x ∉ band R) (w : ℝ) :
    retained R L Θ H y Ψ x w = 0 := by
  simp only [retained,taper.outer hx,Complex.ofReal_zero,zero_mul]

theorem retained.identity (h : Physical a b c d z₀ z₁ R D C L p ρ Θ H)
    (hf : ∀ x ∈ band R, ∃ U V Q T,
      Frame a b (box c d z₀ z₁) p K B C G (phi Θ x) (entry H) (y x) (Ψ x) U V Q T)
    (x w : ℝ) :
    leading L ρ Ψ (retained R L Θ H y Ψ) x w =
      (taper R x:ℂ)*transformed c d z₀ z₁ L ρ Θ H x w := by
  by_cases hx : x ∈ band R
  · obtain ⟨U,V,Q,T,hF⟩ := hf x hx
    have hp : Continuous (phi Θ x w) :=
      hF.phase.comp (continuous_const.prodMk continuous_id :
        Continuous (fun z : Plane => (w,z)))
    have hs : Function.support (entry H w) ⊆ box c d z₀ z₁ :=
      fun z hz => (hF.support w z hz).2
    rw [transformed_identity h.positive.le h.output h.time hp (hF.amp.slice w) hs (y x w) (Ψ x w),
      leading,retained,centeredFamily]
    ring
  · rw [leading,retained.vanish hx,taper.outer hx,Complex.ofReal_zero]
    ring

end Flandrin.OpposingTemporal.Stationary
