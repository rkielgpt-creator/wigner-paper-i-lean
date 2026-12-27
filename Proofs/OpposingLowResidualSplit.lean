module
public import OpposingLowResidualSum

@[expose] public section

/-! Exact subtraction of the portion covered by the uniform strip
estimate, with measurable boundaries in the original variables. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (LowMask)
open Flandrin.OpposingShell (Data dyadic dyadic_pos)
open scoped Classical Real Interval ComplexConjugate
variable {a b c d r e M T d₀ A W : ℝ} {H : VAmplitude} {m : ℝ × ℝ → ℂ}
variable {j : ℕ} {χ ψE : ℝ → ℝ} {J : Finset Triple} {i : ℤ}

theorem residualDensity_integrable (hp : Panel a b c d r) (hh : ChartMask a b c d H)
    (he : 0 < e) (hM : 1 ≤ M) (hT : 0 < T) (hd : d₀ ≤ 1)
    (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (hJ : ∀ p ∈ J, dyadic p.2.2 ≤ 1) (hq : dyadic i ≤ 1)
    (hm : LowMask (paperB e) (dyadic i) d₀ m) (s : ℝ) (ℓ : ℕ) (v f : Data ℝ) :
    Integrable (residualDensity e M s T j χ m ℓ ψE H J i v f) (lowJointMeasure m) := by
  let P := J.filter (fun p => p.1 = i)
  let F := fun p => selectedJoint e j χ m ℓ ψE H (dyadicParams M p) v f
  have hi := lowJoint_integrable he hM (dyadic_pos i) hq hd hT hm hj hχ hs s ℓ v f
  have hF (p) (h : p ∈ P) : Integrable (F p) (lowJointMeasure m) := by
    obtain ⟨hp',hi'⟩ := Finset.mem_filter.mp h
    have hq' : (dyadicParams M p).q = dyadic i := congrArg dyadic hi'
    exact selectedJoint_integrable (p:=dyadicParams M p) hp hh he hM (dyadic_pos _)
      (hq'.trans_le hq) (dyadic_pos _) (hJ p hp') hd (by rw [hq']; exact hm) hj hχ hE hs ℓ v f
  refine (hi.sub (integrable_finsetSum _ hF)).congr ?_
  filter_upwards with x
  simp only [Pi.sub_apply,lowJoint,F,selectedJoint,dyadicParams,residualWeight,P,sub_mul,mul_sub,
    Finset.sum_mul,Finset.mul_sum,residualDensity]

def outerResidual (e M s T : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ) (ℓ : ℕ)
    (ψE : ℝ → ℝ) (H : VAmplitude) (J : Finset Triple) (i : ℤ) (v f : Data ℝ)
    (A W : ℝ) :=
  ∫ x, if x.1 ∈ timeStrip e (dyadic i) W ∧ x.2.2 ≤ A then 0 else
    residualDensity e M s T j χ m ℓ ψE H J i v f x ∂lowJointMeasure m

theorem residualPair_split {s : ℝ} {ℓ : ℕ} {v f : Data ℝ} (A : ℝ) (hW : 0 ≤ W)
    (hi : Integrable (residualDensity e M s T j χ m ℓ ψE H J i v f) (lowJointMeasure m)) :
    residualPair e M s T j χ m ℓ ψE H J i v f =
      stripResidual e M s T j χ m ℓ ψE H J i v f A W +
      outerResidual e M s T j χ m ℓ ψE H J i v f A W := by
  let S := {x : ResidualPoint | x.1 ∈ timeStrip e (dyadic i) W ∧ x.2.2 ≤ A}
  have hm : MeasurableSet S := (measurable_fst (timeStrip_volume e (dyadic_pos i) hW).1).inter
    ((measurable_snd.comp measurable_snd) measurableSet_Iic)
  let G := residualDensity e M s T j χ m ℓ ψE H J i v f
  have ho : outerResidual e M s T j χ m ℓ ψE H J i v f A W =
      ∫ x, (Sᶜ.indicator G) x ∂lowJointMeasure m := by
    apply integral_congr_ae
    filter_upwards with x
    change (if x ∈ S then 0 else G x) = _
    by_cases h : x ∈ S <;> simp [h]
  have ht : stripResidual e M s T j χ m ℓ ψE H J i v f A W =
      ∫ x, S.indicator G x ∂lowJointMeasure m := by
    apply integral_congr_ae
    filter_upwards with x
    change (if x ∈ S then G x else 0) = _
    by_cases h : x ∈ S <;> simp [h]
  rw [ho,ht]
  change (∫ x, G x ∂lowJointMeasure m) = (∫ x, (S.indicator G) x ∂lowJointMeasure m) + _
  rw [← integral_add (hi.indicator hm) (hi.indicator hm.compl)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ S <;> simp [G,h]

end Flandrin.OpposingTemporal.Stationary.Low
