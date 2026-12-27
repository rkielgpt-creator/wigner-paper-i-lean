module
public import OpposingProfilePair

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {a b c d r e M s T d₀ a₁ c₁ L c₀ : ℝ} {H : VAmplitude}
variable {j : ℕ} {χ ψ ψE : ℝ → ℝ}

theorem profile_residual_pair (hp : Panel a b c d r) (hh : ChartMask a b c d (actualChart H))
    (he : 0 < e) (hM : 1 ≤ M) (hT : 0 < T) (hd : d₀ ≤ 1)
    (hψ : ∀ τ, ψ τ ∈ Icc (0:ℝ) 1) (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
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
    have hm' : m = actualShell e (dyadicParams M p).R a₁ c₁ L c₀ ψ (dyadicParams M p).q := by
      rw [hq']
      rfl
    unfold F
    rw [hm']
    exact profile_joint_integrable (p:=dyadicParams M p) hp hh he hM (dyadic_pos _)
      (hq'.trans_le hq) (dyadic_pos _) (hJ p hp') hd hψ (by rw [hq']; exact hm) hj hχ hE hs ℓ v f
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
    exact profile_time_pair (p:=dyadicParams M p) hh (zero_lt_one.trans_le hM)
      (dyadic_pos _) (dyadic_pos _) v f ht
  rw [retained_low_joint hm.measurable hi,hsum,← integral_finsetSum _ hF,
    ← integral_sub hi (integrable_finsetSum _ hF)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [m,lowJoint,F,selectedJoint,dyadicParams,residualWeight,P,sub_mul,mul_sub,
    Finset.sum_mul,Finset.mul_sum]

#print axioms profile_residual_pair
end Flandrin.OpposingTemporal.Stationary.Low
