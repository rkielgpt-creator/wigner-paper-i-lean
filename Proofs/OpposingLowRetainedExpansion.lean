module
public import OpposingLowRetainedPair

@[expose] public section

/-! Unconditional harmonic expansion of the masked, time-integrated
low block on arbitrary physical inputs. Both spatial cutoffs and the
physical weight are inside the scalar pairings. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (retainedBlock LowMask)
open scoped InnerProductSpace Topology Real

variable {e M q d K : ℝ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

theorem retained_low_expansion (hm : LowMask (paperB e) q d m)
    (he : 0 < e) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1) (hd : d ≤ 1)
    (hK : 0 < K) (hχ : Continuous χ) (s T : ℝ) (j : ℕ) (v f : PhysicalH 4) :
    HasSum (fun i : HarmonicLabel => retainedLowPair e M q s T K j χ m i.1
      (retainedCoeff v i) (retainedCoeff f i))
      ⟪v,retainedBlock s T M q (block 4 e (one_div_pos.mpr hM) M j χ m) f⟫_ℂ := by
  classical
  let H := retainedBlock s T M q (block 4 e (one_div_pos.mpr hM) M j χ m)
  have hs := (retained_expansion v).inner (𝕜:=ℂ)
    ((H.continuous.tendsto f).comp (retained_expansion f))
  apply hs.congr'
  apply Filter.Eventually.of_forall
  intro I
  simp only [Function.comp_apply,map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hb (k : HarmonicLabel) := retained_low_pair hm he hM hq hq' hd hK hχ s T j i.1
    (harmonicVector k) (harmonicVector i) (retainedCoeff v k) (retainedCoeff f i)
  simp only [harmonicVector_fixed] at hb
  unfold H
  rw [sum_inner,Finset.sum_eq_single_of_mem i hi]
  · rw [hb i,inner_self_eq_norm_sq_to_K,harmonicVector_orthonormal.norm_eq_one,
      RCLike.ofReal_one,one_pow,mul_one]
  · intro k _ hki
    rw [hb k,harmonicVector_orthonormal.inner_eq_zero hki,mul_zero]

end Wigner.Opposing.Tube
