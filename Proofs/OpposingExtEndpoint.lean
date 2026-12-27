module
public import OpposingExtIntegral
public import OpposingExtSum

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set MeasureTheory Flandrin.OpposingShell
open Flandrin.OpposingTemporal.Stationary.Low (actualShell)
open scoped Real ContDiff

variable {e δ μ A a R s T d u v : ℝ}

/-- Arbitrary fixed exterior windows determine how small the relative cutoff
must be. Thereafter the kernel estimate is uniform in both physical scales. -/
theorem exterior_kernel (w : RetainedWindows e δ μ A a R s T d u v) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1/24 ∧ ∀ {c L l : ℝ}, 0 < c → c ≤ c₁ →
    1 ≤ L → 4*shearB e*l ≤ c → ∀ j : ℕ, ∀ {χ : ℝ → ℝ},
    ContDiff ℝ ∞ χ → ExteriorKernelBounds e L l c s a R T j χ := by
  obtain ⟨r,hr,h⟩ := temporal_estimate w
  refine ⟨min r (1/24),lt_min hr (by norm_num),min_le_right _ _,?_⟩
  intro c L l hc hc' hL hl j χ hχ
  obtain ⟨D,hD,hb⟩ := h (hc'.trans (min_le_left _ _)) l j hχ
  refine ⟨D,hD,?_⟩
  intro M q hM hq hq' _ X Y hm
  have hs : Scale e L l c M q :=
    ⟨hL,hc,hc'.trans (min_le_right _ _),hl,hM,hq,hq'⟩
  have hM' := zero_lt_one.trans_le hM
  have hx := Wide.weight_pos X
  have hy := Wide.weight_pos Y
  refine hs.integral_bound (D:=D/(M*q)^3*Wide.weight X*Wide.weight Y)
    (by positivity) hχ X Y ?_
  exact fun ha t ht => hb (hs.setup ha) ha ht X Y hm

/-- The full absolute exterior sum for the actual low shell. The finite
dyadic index set may depend on M. -/
theorem exterior_summable (w : RetainedWindows e δ μ A a R s T d u v) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1/24 ∧
    ∀ {c L l : ℝ} {j : ℕ} {χ : ℝ → ℝ}, 0 < e → 1 ≤ L → 0 < c → c ≤ c₁ →
      4*shearB e*l ≤ c → l ≤ 1/16 → j ≤ 2 → ContDiff ℝ ∞ χ →
      tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
        ∀ I : Finset ℤ, (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) →
        let ψ := fun τ => retainedCut (τ/l)
        let m := fun i => actualShell e M (1/2) l L c ψ (dyadic i)
        ∑ i ∈ I, ‖exteriorBlocks e hM j χ m s a R T i‖ ≤ C := by
  obtain ⟨c₁,hc₁,hc₂,h⟩ := exterior_kernel w
  refine ⟨c₁,hc₁,hc₂,?_⟩
  intro c L l j χ he hL hc hc' hl hl' hj hχ hs
  exact exterior_sum he hl' hc (hc'.trans hc₂) hj hχ.continuous hs
    (h hc hc' hL hl j hχ)

#print axioms exterior_kernel
#print axioms exterior_summable
end Wigner.Opposing.Tube.Ext
