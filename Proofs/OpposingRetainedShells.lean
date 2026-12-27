module
public import OpposingRetainedError

@[expose] public section

/-! The inserted physical multipliers satisfy the overlap hypothesis
of the synthesis estimates uniformly in the level M. -/
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low OpposingCutoff.Small

variable {ε δ μ A s T a R M q γ₀ d u v : ℝ} {j : ℕ} {χ : ℝ → ℝ}

def outputShell (ε M u v : ℝ) (i : ℤ) : Symbol Four :=
  swapSymbol ε ((annularMask u v).physical 4 (dyadic i*√M))

theorem outputShell_value (ε u v : ℝ) (hM : 0 < M) (i : ℤ) (ξ : Four) :
    (outputShell ε M u v i).value ξ =
      ((annularMask u v).fn ((‖(2*π*√(paperB ε)) • ξ‖/(dyadic i*√M))^2):ℂ) := by
  have h := mul_pos (dyadic_pos i) (Real.sqrt_pos.mpr hM)
  have he := symbol_match (d:=4) (annularMask u v) one_pos h ε ξ
  rw [Real.sqrt_one,mul_one,one_mul,normalizedSymbol,smul_comm,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_eq_div] at he
  exact he

theorem outputShell_overlap (hu : 0 < u) (hv : 0 < v) (ε : ℝ) :
    ∃ w : ℕ, ∀ M : ℝ, 0 < M → Overlap (outputShell ε M u v) (overlapFactor w) := by
  obtain ⟨k,_,hk⟩ := exists_nat_pow_near
    (le_max_left (1:ℝ) (2*v/(u/2))) (by norm_num : (1:ℝ) < 2)
  have hw : 2*v ≤ u/2*2^(k+1) := by
    rw [mul_comm (u/2)]
    exact ((div_lt_iff₀ (half_pos hu)).mp ((le_max_right _ _).trans_lt hk)).le
  refine ⟨k+1,?_⟩
  intro M hM
  let r (ξ : Four) := ‖(2*π*√(paperB ε)) • ξ‖
  have h : Shells (outputShell ε M u v) r (u/2*√M) 2 (k+1) := by
    intro i ξ hi
    rw [outputShell_value ε u v hM i ξ] at hi
    have ht := mul_pos (dyadic_pos i) (sqrt_pos.mpr hM)
    have hlo : u/2 ≤ r ξ/(dyadic i*√M) := by
      by_contra! hn
      have hn₀ : 0 ≤ r ξ/(dyadic i*√M) := div_nonneg (norm_nonneg _) ht.le
      exact hi (by rw [annularMask_inner v hu hn₀ hn.le,Complex.ofReal_zero])
    have hhi : r ξ/(dyadic i*√M) ≤ 2*v := by
      by_contra! hn
      exact hi (by rw [annularMask_outer u hv hn.le,Complex.ofReal_zero])
    constructor
    · change u/2*√M*dyadic i ≤ r ξ
      exact (show u/2*√M*dyadic i = u/2*(dyadic i*√M) by ring).trans_le
        ((le_div_iff₀ ht).mp hlo)
    · change r ξ ≤ u/2*√M*dyadic i*2^(k+1)
      exact ((div_le_iff₀ ht).mp hhi).trans
        ((mul_le_mul_of_nonneg_right hw ht.le).trans_eq (by ring))
  exact h.overlap (by positivity) (by norm_num)

theorem physicalCoordinates_sub (P Q : PhysOp 4) :
    physicalCoordinates (P-Q) = physicalCoordinates P - physicalCoordinates Q := by
  apply ContinuousLinearMap.ext
  intro x
  let U := scaler 4 one_pos
  change U (P (U.symm x)-Q (U.symm x)) = U (P (U.symm x))-U (Q (U.symm x))
  exact map_sub U _ _

def retainedBlocks (ε : ℝ) (hM : 0 < M) (j : ℕ) (χ : ℝ → ℝ)
    (m : ℤ → ℝ × ℝ → ℂ) (s T : ℝ) (i : ℤ) :=
  retainedBlock s T M (dyadic i) (lowBlocks ε hM j χ m i)

theorem retained_error_sum (w : LowWindow (paperB ε) δ μ A a R)
    (hw : OutputWindow ε s T δ A d u v) (hγ : γ₀ ≤ d)
    (hε : 0 < ε) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB ε))) (1/(16*shearB ε))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
      ∀ (I : Finset ℤ) (m : ℤ → ℝ × ℝ → ℂ),
      (∀ i ∈ I, dyadic i ≤ d) → (∀ i ∈ I, 1 ≤ M*dyadic i) →
      (∀ i ∈ I, LowMask (paperB ε) (dyadic i) γ₀ (m i)) →
      let Y := retainedBlocks ε hM j χ m s T
      ∑ i ∈ I, ‖physicalCoordinates (Y i) -
        (freqOp (outputShell ε M u v i)).comp (physicalCoordinates (Y i))‖ ≤ D := by
  obtain ⟨P,hP,h⟩ := retained_shell_error w hw hγ hε hj hχ hs
  refine ⟨P*2,by positivity,?_⟩
  intro M hM hl I m hf hL hm Y
  apply sum_low_dyadic hL hP
  intro i hi n hn
  rw [outputShell,← physicalCoordinates_transform,← physicalCoordinates_comp,
    ← physicalCoordinates_sub,physicalCoordinates_norm]
  exact h M hM hl (dyadic i) (dyadic_pos i) (hf i hi) n hn (m i) (hm i hi)

end Flandrin.OpposingShell
