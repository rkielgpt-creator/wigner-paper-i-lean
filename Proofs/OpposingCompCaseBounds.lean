module
public import OpposingCompCaseMerge

@[expose] public section

/-! Additivity on a partition of the actual bands and removal of
the tiny projection on the simultaneous localization range. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d C D M e a₁ c₁ L c₀ K τ : ℝ} {j : ℕ}
variable {G : Params → ℕ → ℝ → ℝ → ℂ} {H : VAmplitude} {χ ψ ψE : ℝ → ℝ}
variable {J T : Finset Triple} {I : Finset ℤ}

variable {t E : ℝ}

structure CaseBounds (G : Params → ℕ → ℝ → ℝ → ℂ) (M : ℝ) (I : Finset ℤ)
    (J : Finset Triple) (K t τ C D E : ℝ) : Prop where
  time : ∀ p ∈ J, p.1 ∈ I
  radius : ∀ p ∈ J, dyadic p.2.2 ≤ 1
  ratio : ∀ p ∈ J, dyadic p.2.1 ≤ K*dyadic p.2.2
  gain : GainEstimate G M J C
  detuning : ∀ T ⊆ J, (∀ p ∈ T, dyadic p.2.2 ≤ t*dyadic p.1) → RatioEstimate G M T D
  double : ∀ T ⊆ J, (∀ p ∈ T, 1 ≤ (dyadicParams M p).M ∧
      dyadic p.1 ≤ τ*dyadic p.2.2 ∧ 2*dyadic p.2.1 ≤ τ*dyadic p.2.2) →
    SquarePair I (fun i ℓ v g => scalarFiberPair G M T i (ℓ+1) v g) E

theorem CaseBounds.restrict (h : CaseBounds G M I J K t τ C D E) (ht : T ⊆ J) :
    CaseBounds G M I T K t τ C D E :=
  ⟨fun p hp => h.time p (ht hp),fun p hp => h.radius p (ht hp),fun p hp => h.ratio p (ht hp),
    gain_restrict h.gain ht,fun S hS => h.detuning S (hS.trans ht),
    fun S hS => h.double S (hS.trans ht)⟩

structure CaseWidths (a b K t τ : ℝ) (w u : ℕ) : Prop where
  positive : 0 < a
  small : 0 < t
  small_le : t ≤ 1
  double : 0 < τ
  width : b ≤ a*2^w
  large : 1 ≤ a*2^u
  upper : 1/τ ≤ t*2^u
  lower : K ≤ (τ/2)*2^u

variable {w u : ℕ}

theorem case_widths (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1) (hτ : 0 < τ) (b K : ℝ) :
    ∃ w u, CaseWidths a b K t τ w u := by
  have hh : (1:ℝ) < 2 := by norm_num
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (b/a) hh
  obtain ⟨u,hu⟩ := pow_unbounded_of_one_lt (max (1/a) (max ((1/τ)/t) (K/(τ/2)))) hh
  obtain ⟨h₁,h'⟩ := max_lt_iff.mp hu
  obtain ⟨h₂,h₃⟩ := max_lt_iff.mp h'
  refine ⟨w,u,ha,ht,ht',hτ,?_,?_,?_,?_⟩
  · rw [mul_comm]; exact ((div_lt_iff₀ ha).mp hw).le
  · rw [mul_comm]; exact ((div_lt_iff₀ ha).mp h₁).le
  · rw [mul_comm]; exact ((div_lt_iff₀ ht).mp h₂).le
  · rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp h₃).le

def compactCost (w u : ℕ) (C : ℝ) := C*gainCost*((u:ℝ)+1)*overlapFactor w
def tinyCost (w : ℕ) (C D : ℝ) := (C+D)*rootCost*tailCost*overlapFactor w
def massCost (w : ℕ) (C : ℝ) := C*gainCost*(2*gridCost)*overlapFactor w

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
