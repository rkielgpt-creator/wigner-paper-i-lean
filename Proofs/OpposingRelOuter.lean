module
public import OpposingRelActive

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

/-- The strip budget P can be chosen after the threshold K, all
cutoffs and the fixed radial chart. No estimate is needed on shells
vanishing by the support of the temporal factors. -/
def LowOuterBounds (e δ s T a K L c₀ l : ℝ) (j : ℕ)
    (ψE χ : ℝ → ℝ) (H : VAmplitude) : Prop :=
  ∃ P B : ℝ, 0 ≤ P ∧ 0 ≤ B ∧ ∀ M : ℝ, 1 ≤ M → ∀ I : Finset ℤ,
    (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l ∧ L < 4*c₀*(M*dyadic i)) →
    ∃ (J : Finset Triple) (A W D : ℤ → ℝ),
      (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ) ∧
      (∀ p ∈ J, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) ∧
      (∀ p ∈ J, tinyEnergy M (dyadic p.1) ≤ inputScale (dyadicParams M p)*a) ∧
      (∀ i ∈ I, 0 ≤ A i ∧ 0 ≤ W i ∧ M^2*A i*W i ≤ P*√(M*dyadic i)) ∧
      (∀ i ∈ I, 0 ≤ D i) ∧ (∑ i ∈ I, D i) ≤ B ∧
      let ψ := fun τ => retainedCut (τ/l)
      let m := fun i => actualShell e M (1/2) l L c₀ ψ (dyadic i)
      ∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
        (∀ᵐ V, V < tinyEnergy M (dyadic i) → (f:Data ℝ) V = 0) →
        ‖outerResidual e M s T j χ (m i) ℓ ψE H J i v f (A i) (W i)‖ ≤ D i * (‖v‖ * ‖f‖)

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ : ℝ}

theorem low_residual_from_outer {K L l c₀ : ℝ} {j : ℕ} {ψE χ : ℝ → ℝ} {H : VAmplitude}
    (hp : Panel a b c d r) (hh : ChartMask a b c d H) (he : 0 < e) (hT : 0 < T)
    (hL : 0 < L) (hl : l ≤ 1/16) (hc : 0 < c₀) (hc' : c₀ ≤ 1/24)
    (hj : j ≤ 2) (hχ : Continuous χ) (hE : Continuous ψE)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)))
    (h : LowOuterBounds e δ s T a K L c₀ l j ψE χ H) :
    LowResidualBounds e δ s T a K L c₀ l j ψE χ H := by
  obtain ⟨P,B,hP,hB,hb⟩ := h
  obtain ⟨C,hC,hu⟩ := residual_strip_sum (d₀:=1) hp hh hE hT hj hχ hs hP
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  intro M hM I hI
  let act := fun i => L < 4*c₀*(M*dyadic i)
  let F := I.filter act
  have hf (i) (h : i ∈ F) := Finset.mem_filter.mp h
  have hF (i) (h : i ∈ F) := hI i (hf i h).1
  obtain ⟨J,A,W,D,hJ,hj',ht,hw,hD,hsum,herr⟩ :=
    hb M hM F (fun i h => ⟨(hF i h).1,(hF i h).2,(hf i h).2⟩)
  obtain ⟨R,hR,hR',hr⟩ := hu M hM J (fun p h => (hj' p h).1) F
    (fun i h => (hF i h).1) A W hw
  refine ⟨J,fun i => if act i then R i + D i else 0,?_,hj',ht,?_,?_,?_⟩
  · intro p h
    exact ⟨(hf _ (hJ p h).1).1,(hJ p h).2⟩
  · intro i hi
    dsimp only
    split
    next ha =>
      have hi' : i ∈ F := Finset.mem_filter.mpr ⟨hi,ha⟩
      exact add_nonneg (hR i hi') (hD i hi')
    next => exact le_rfl
  · rw [← Finset.sum_filter,Finset.sum_add_distrib]
    exact add_le_add hR' hsum
  intro ψ m i hi ℓ v f hf'
  dsimp only
  by_cases ha : act i
  · have hi' : i ∈ F := Finset.mem_filter.mpr ⟨hi,ha⟩
    have hq : 2*dyadic i ≤ 1 := by linarith [(hF i hi').2]
    have hψ : Continuous ψ :=
      retained_cut_smooth.continuous.comp (show Continuous (fun τ : ℝ => τ/l) by fun_prop)
    have hm : Flandrin.OpposingCutoff.Small.LowMask (paperB e) (dyadic i) 1 (m i) :=
      actualShell_low (dyadic_pos _) hq hc (by linarith) (by linarith) hψ
        (fun _ => retained_cut_range _)
    have ht' := residualDensity_integrable hp hh he hM hT le_rfl hj hχ hE hs (J:=J)
      (fun p h => (hj' p h).1) (i:=i) (by linarith) hm s ℓ v f
    rw [ite_eq_left ha,residualPair_split (A i) (hw i hi').2.1 ht',add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hr i hi' _ hm s ℓ v f)
      (herr i hi' ℓ v f hf'))
  rw [ite_eq_right ha,zero_mul,residual_inactive (zero_lt_one.trans_le hM) hL hc ha,
    norm_zero]

#print axioms low_residual_from_outer
end Flandrin.OpposingTemporal.Stationary.Low
