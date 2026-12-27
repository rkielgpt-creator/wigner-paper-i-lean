module
public import OpposingTemporalDifferentiated

@[expose] public section

/-!
A moving frame in physical coordinates. A coordinate z below is a
displacement, independent of the energy parameter. The two derivatives are
taken along w ↦ y(w)+z, before any scaling by the large parameter.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped Interval

abbrev RealFamily := ℝ → Plane → ℝ
def frameDeriv (y : ℝ → Plane) (F G : Family) :=
  ∀ w z, HasDerivAt (fun t => F t (y t+z)) (G w (y w+z)) w
def exponent (P : RealFamily) (ψ : ℝ → ℝ) : Family :=
  fun w z => ((P w z-ψ w : ℝ):ℂ) * Complex.I
def movingWave (L : ℝ) (y : ℝ → Plane) (P : RealFamily) (ψ : ℝ → ℝ) : Family :=
  fun w z => wave (scaledPhase L (y w) (ψ w) (P w) z)
def movingCoeff (L : ℝ) (y : ℝ → Plane) (Q : Family) : Family :=
  fun w => dilate (√L) (y w) L (Q w)

variable {a b L p C : ℝ} {P : RealFamily} {y : ℝ → Plane} {ψ : ℝ → ℝ}
    {A U V Q R E : Family}

theorem frameDeriv.moved (h : frameDeriv y A U) (r : ℝ) :
    parameterDeriv (Stationary.moved r y A) (Stationary.moved r y U) :=
  fun w z => h w (r⁻¹ • z)

theorem movingCoeff.deriv (h : frameDeriv y Q R) (L : ℝ) :
    parameterDeriv (movingCoeff L y Q) (movingCoeff L y R) :=
  fun w z => (h w ((√L)⁻¹ • z)).const_mul (L:ℂ)

theorem movingCoeff.joint (hq : Stationary.joint Q) (hy : Continuous y) (L : ℝ) :
    Stationary.joint (movingCoeff L y Q) :=
  Continuous.mul (continuous_const (y:=(L:ℂ))) (hq.moved hy (√L))

theorem movingWave.deriv (h : frameDeriv y (exponent P ψ) Q) (L : ℝ) :
    parameterDeriv (movingWave L y P ψ) (movingWave L y P ψ * movingCoeff L y Q) := by
  intro w z
  have hd := ((h w ((√L)⁻¹ • z)).const_mul (L:ℂ)).cexp
  simpa only [movingWave,movingCoeff,dilate,exponent,Pi.mul_apply,wave,scaledPhase,affine,
    Complex.ofReal_mul,mul_assoc] using hd

theorem movingWave.joint (hp : Continuous (Function.uncurry P))
    (hψ : Continuous ψ) (hy : Continuous y) (L : ℝ) : Stationary.joint (movingWave L y P ψ) := by
  have hg : Continuous (fun q : ℝ × Plane => (q.1,affine (√L) (y q.1) q.2)) := by
    unfold affine
    fun_prop
  exact wave_continuous.comp (continuous_const.mul ((hp.comp hg).sub (hψ.comp continuous_fst)))

theorem amplitude_of_parametric (hE : joint E) (hA : boundedFamily A)
    (hU : boundedFamily U) (hV : boundedFamily V) (hQ : joint Q) (hR : joint R)
    (hE' : parameterDeriv E (E*Q)) (hA' : parameterDeriv A U)
    (hU' : parameterDeriv U V) (hQ' : parameterDeriv Q R)
    (ha : A a = 0 ∧ U a = 0) (hb : A b = 0 ∧ U b = 0)
    (hn : ∀ w ∈ [[a,b]], ‖integrate (E*A) w‖ ≤ C ∧
      ‖integrate (E*first A U Q) w‖ ≤ C*p ∧
      ‖integrate (E*second A U V Q R) w‖ ≤ C*p^2) :
    amplitude a b C p (integrate (E*A)) := by
  have h₀ := boundedFamily.mul hE hA
  have h₁ := boundedFamily.mul hE (first_bounded hA hU hQ)
  have h₂ := boundedFamily.mul hE (second_bounded hA hU hV hQ hR)
  exact ⟨integrate (E*first A U Q),integrate (E*second A U V Q R),
    fun w _ => h₀.deriv h₁ (wave_first hE' hA') w,
    fun w _ => h₁.deriv h₂ (wave_second hE' hA' hU' hQ') w,
    h₂.cont.continuousOn,by simp [integrate,ha.1],by simp [integrate,hb.1],
    by simp [integrate,first,ha.1,ha.2],by simp [integrate,first,hb.1,hb.2],hn⟩

def inside (a b : ℝ) (S : Set Plane) (A : Family) :=
  ∀ w z, A w z ≠ 0 → w ∈ Ioo a b ∧ z ∈ S

theorem inside.endpoints {S : Set Plane} (ha : inside a b S A) : A a = 0 ∧ A b = 0 := by
  constructor
  · funext z
    by_contra h
    exact lt_irrefl _ (ha a z h).1.1
  · funext z
    by_contra h
    exact lt_irrefl _ (ha b z h).1.2

theorem inside.bound {S : Set Plane} {r : ℝ} (h : inside a b S A) (ha : joint A)
    (hy : Continuous y) (hr : 0 < r) (hs : IsCompact S) :
    boundedFamily (moved r y A) :=
  boundedFamily.moved (a:=a) (b:=b) ha hy hr hs
    (fun w z hz => ⟨Ioo_subset_Icc_self (h w z hz).1,(h w z hz).2⟩)

end Flandrin.OpposingTemporal.Stationary
