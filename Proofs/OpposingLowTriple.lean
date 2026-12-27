module
public import OpposingLowRatioGrid

@[expose] public section

/-! Exact reindexing of the triples (q,η,ρ) by either pair of
supplementary indices. No parity restriction is imposed on the
common detuning index. The projection to q automatically keeps
only frequencies for which the η index is integral. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell

abbrev Triple := ℤ × ℤ × ℤ

def dyadicParams (R : ℝ) (p : Triple) : Params :=
  ⟨R,dyadic p.1,dyadic p.2.1,1,dyadic p.2.2,0⟩

def rhoIndex (p : Triple) := p.2.2 - p.2.1
def etaIndex (p : Triple) := p.2.1 - p.1
def detuneIndex (p : Triple) := p.1 + 2*p.2.1

variable {a b K C R D : ℝ} {A : Params → ℕ → Operator ℝ}
variable {w : ℕ} {p : Triple} {k m : ℤ}

theorem dyadic_ratio_rho (R : ℝ) (h : rhoIndex p = k) :
    (dyadicParams R p).rho = dyadic k * (dyadicParams R p).eta := by
  simp only [← h,dyadicParams,rhoIndex,dyadic,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact (div_mul_cancel₀ _ (by positivity)).symm

theorem dyadic_ratio_eta (R : ℝ) (h : etaIndex p = m) :
    (dyadicParams R p).eta = dyadic m * (dyadicParams R p).q := by
  simp only [← h,dyadicParams,etaIndex,dyadic,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact (div_mul_cancel₀ _ (by positivity)).symm

theorem dyadic_detuning (R : ℝ) (h : detuneIndex p = m) :
    (dyadicParams R p).lambda*(dyadicParams R p).eta^2 = R*dyadic m := by
  rw [← h,detuneIndex,show (2:ℤ)*p.2.1 = p.2.1+p.2.1 by ring]
  simp only [dyadicParams,Params.lambda,dyadic,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem dyadic_large (R : ℝ) (h : ¬ etaIndex p ≤ 5) :
    32*(dyadicParams R p).q ≤ (dyadicParams R p).eta := by
  rw [dyadic_ratio_eta R (rfl : etaIndex p = etaIndex p)]
  have hl : dyadic 5 ≤ dyadic (etaIndex p) :=
    zpow_le_zpow_right₀ (by norm_num) (not_le.mp h).le
  rw [show dyadic 5 = 32 by norm_num [dyadic]] at hl
  exact mul_le_mul_of_nonneg_right hl (dyadic_pos _).le

theorem rhoIndex_nonpos (hK : 1 ≤ K) (hs : LargeDetuning K (dyadicParams R p)) :
    rhoIndex p ≤ 0 := by
  have h := (le_mul_of_one_le_left hs.rho.le hK).trans hs.ratio
  have hl : dyadic p.2.2 ≤ dyadic p.2.1 := h
  exact sub_nonpos.mpr ((zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hl)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {B : ℤ → Operator X} {Q : ℤ → Symbol X} {U : ℤ → Data ℝ →L[ℂ] Data X}

def harmonicBlock (A : Params → ℕ → Operator ℝ) (B : ℤ → Operator X) (Q : ℤ → Symbol X)
    (U : ℤ → Data ℝ →L[ℂ] Data X) (R : ℝ) (n : ℕ) (p : Triple) :=
  (synthesisOp B Q p.1).comp ((U p.1).comp (A (dyadicParams R p) n))

theorem project_q (A : Params → ℕ → Operator ℝ) (B : ℤ → Operator X) (Q : ℤ → Symbol X)
    (U : ℤ → Data ℝ →L[ℂ] Data X) (R : ℝ) (n : ℕ)
    (I : Finset Triple) (g : ℤ → Triple) (hg : ∀ p ∈ I, g p.1 = p) :
    ∑ p ∈ I, harmonicBlock A B Q U R n p =
      grouped A B Q U n (dyadicParams R ∘ g) (I.image Prod.fst) := by
  have hi : InjOn Prod.fst (I : Set Triple) := fun p hp q hq he =>
    (hg p hp).symm.trans ((congrArg g he).trans (hg q hq))
  rw [grouped,Finset.sum_image hi]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [harmonicBlock,Function.comp_apply,hg p hp]

theorem EnergyBlocks.short_group (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q) (hU : ∀ i, ‖U i‖ ≤ 1)
    (hw : b ≤ a*2^w) (hR : 0 < R) (n : ℕ) (I : Finset Triple)
    (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p) ∧ rhoIndex p = k ∧ etaIndex p = m) :
    ‖∑ p ∈ I, harmonicBlock A B Q U R n p‖ ≤
      D*(C*dyadic k*(8*√(dyadic m)))*overlapFactor w := by
  let g (i : ℤ) : Triple := (i,i+m,i+m+k)
  have hg (p : Triple) (hp : p ∈ I) : g p.1 = p := by
    obtain ⟨_,hk,hm⟩ := hf p hp
    simp only [g,Prod.ext_iff,rhoIndex,etaIndex] at *
    exact ⟨True.intro,by omega,by omega⟩
  rw [project_q A B Q U R n I g hg]
  apply h.ratio_sum hQ hB hU hw hR (dyadic_pos k) (dyadic_pos m)
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hs,hk,hm⟩ := hf p hp
  simp only [Function.comp_apply,hg p hp]
  exact ⟨hs,rfl,rfl,dyadic_ratio_eta R hm,dyadic_ratio_rho R hk⟩

theorem EnergyBlocks.long_group (h : EnergyBlocks a b K C A)
    (hQ : Overlap Q D) (hB : Left B Q) (hU : ∀ i, ‖U i‖ ≤ 1)
    (hw : b ≤ a*2^w) (hR : 0 < R) (n : ℕ) (I : Finset Triple)
    (hf : ∀ p ∈ I, LargeDetuning K (dyadicParams R p) ∧
      rhoIndex p = k ∧ ¬ etaIndex p ≤ 5 ∧ detuneIndex p = m) :
    ‖∑ p ∈ I, harmonicBlock A B Q U R n p‖ ≤
      D*(C*dyadic k*detuneWeight (R*dyadic m))*overlapFactor w := by
  let g (i : ℤ) : Triple := (i,(m-i)/2,(m-i)/2+k)
  have hg (p : Triple) (hp : p ∈ I) : g p.1 = p := by
    obtain ⟨_,hk,_,hm⟩ := hf p hp
    simp only [g,Prod.ext_iff,rhoIndex,detuneIndex] at *
    exact ⟨True.intro,by omega,by omega⟩
  rw [project_q A B Q U R n I g hg]
  apply h.detuning_sum hQ hB hU hw (dyadic_pos k) (mul_pos hR (dyadic_pos m))
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨hs,hk,ht,hm⟩ := hf p hp
  simp only [Function.comp_apply,hg p hp]
  exact ⟨hs,rfl,dyadic_large R ht,dyadic_detuning R hm,dyadic_ratio_rho R hk⟩

end Flandrin.OpposingTemporal.Stationary.Low
