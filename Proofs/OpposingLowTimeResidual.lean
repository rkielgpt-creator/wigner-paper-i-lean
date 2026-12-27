module
public import OpposingLowTimeFubini

@[expose] public section

/-! The full low comparison on a common original time and energy
measure. All selected bands are removed by a single explicit weight. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (LowMask lowWeight maskMeasure)
open Flandrin.OpposingShell (Data dyadic dyadic_pos)
open scoped Real Interval ComplexConjugate
variable {a b c d r e M q s T d₀ a₁ c₁ L c₀ : ℝ} {H : VAmplitude}
variable {j ℓ : ℕ} {χ ψ ψE : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

theorem retained_low_joint {v f : Data ℝ} (hm : Measurable m)
    (hi : Integrable (lowJoint e M q s T j χ m ℓ v f) (lowJointMeasure m)) :
    retainedLowPair e M q s T 1 j χ m ℓ v f =
      ∫ x, lowJoint e M q s T j χ m ℓ v f x ∂lowJointMeasure m := by
  unfold lowJointMeasure at hi ⊢
  rw [integral_prod _ hi,retainedLowPair,maskMeasure]
  refine (integral_subtype_comap (μ:=volume) (measurableSet_support hm)
    (fun p => lowWeight e M j χ m p * retainedScalarPair (shearB e) (1/M) p.1 p.2 1
      (lowEnergyMask M q s T) ℓ (retainedRescale 1 v) (retainedRescale 1 f))).trans ?_
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with p hp
  rw [integral_prod _ hp,retainedScalarPair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with U
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with V
  simp only [lowJoint,lowDensity,retainedRescale,Real.sqrt_one,Complex.ofReal_one,one_mul]
  ring

def residualWeight (e M s T : ℝ) (ψE : ℝ → ℝ) (H : VAmplitude) (J : Finset Triple) (i : ℤ)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ :=
  lowEnergyMask M (dyadic i) s T x.2 -
    ∑ p ∈ J with p.1 = i, selectedWeight e ψE H (dyadicParams M p) x.2.1 x.2.2 x.1

def residualPair (e M s T : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (ℓ : ℕ)
    (ψE : ℝ → ℝ) (H : VAmplitude) (J : Finset Triple) (i : ℤ) (v f : Data ℝ) :=
  ∫ x, lowDensity e M j χ m ℓ x.1 x.2.1 x.2.2 *
    (residualWeight e M s T ψE H J i x * (conj (v x.2.1)*f x.2.2)) ∂lowJointMeasure m

theorem actual_residual_pair (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (he : 0 < e) (hM : 1 ≤ M) (hT : 0 < T) (hd : d₀ ≤ 1)
    (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (J : Finset Triple) (hJ : ∀ p ∈ J, dyadic p.2.2 ≤ 1) (i : ℤ) (hq : dyadic i ≤ 1)
    (hm : LowMask (paperB e) (dyadic i) d₀ (actualShell e M a₁ c₁ L c₀ ψ (dyadic i)))
    (s : ℝ) (ℓ : ℕ) (v f : positiveEnergy) :
    let m := actualShell e M a₁ c₁ L c₀ ψ (dyadic i)
    retainedLowPair e M (dyadic i) s T 1 j χ m ℓ (v:Data ℝ) (f:Data ℝ) -
      scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i (ℓ+1) v f =
      residualPair e M s T j χ m ℓ ψE H J i v f := by
  intro m
  let P := J.filter (fun p => p.1 = i)
  let F := fun p => selectedJoint e j χ m ℓ ψE H (dyadicParams M p) v f
  have hi := lowJoint_integrable he hM (dyadic_pos i) hq hd hT hm hj hχ hs s ℓ v f
  have hF (p) (h : p ∈ P) : Integrable (F p) (lowJointMeasure m) := by
    obtain ⟨hp',hi'⟩ := Finset.mem_filter.mp h
    have hq' : (dyadicParams M p).q = dyadic i := congrArg dyadic hi'
    exact selectedJoint_integrable (p:=dyadicParams M p) hp hh he hM (dyadic_pos _)
      (hq'.trans_le hq) (dyadic_pos _) (hJ p hp') hd (by rw [hq']; exact hm) hj hχ hE hs ℓ v f
  have hsum : scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i (ℓ+1) v f =
      ∑ p ∈ P, ∫ x, F p x ∂lowJointMeasure m := by
    apply Finset.sum_congr rfl
    intro p h
    have hi' : p.1 = i := (Finset.mem_filter.mp h).2
    have hq' : (dyadicParams M p).q = dyadic i := congrArg dyadic hi'
    have hm' : m = actualShell e (dyadicParams M p).R a₁ c₁ L c₀ ψ (dyadicParams M p).q := by
      rw [hq']
      rfl
    have ht := hF p h
    unfold F at ht ⊢
    rw [hm'] at ht ⊢
    exact selected_time_pair (p:=dyadicParams M p) hh (zero_lt_one.trans_le hM)
      (dyadic_pos _) (dyadic_pos _) v f ht
  rw [retained_low_joint hm.measurable hi,hsum,← integral_finsetSum _ hF,
    ← integral_sub hi (integrable_finsetSum _ hF)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [m,lowJoint,F,selectedJoint,dyadicParams,residualWeight,P,sub_mul,mul_sub,
    Finset.sum_mul,Finset.mul_sum]

end Flandrin.OpposingTemporal.Stationary.Low
