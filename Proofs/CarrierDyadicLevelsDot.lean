module
public import CarrierDyadicSelectionDot
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Actual dyadic inverse levels on the rapidly growing convex tail

Paper I, p.17, from the failure of an upper polynomial bound to the
positive increasing tail and its dyadic inverse levels. The constant
dyadic index shift keeps the sequence indexed by ℕ. SOURCE ONLY.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set

/-- No polynomial upper bound on the positive real tail. -/
def CarrierNoPolynomialTail (f : ℝ → ℝ) : Prop :=
  ∀ (C : ℝ) (m : ℕ), 0 < C → ∃ u : ℝ, 0 ≤ u ∧ C*(1+u)^m < f u

theorem carrier_two_pow_nat_ge (j : ℕ) : (j : ℝ)+1 ≤ (2:ℝ)^j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [show 0 ≤ (j:ℝ) by positivity]

theorem carrier_exists_two_pow_gt (A : ℝ) : ∃ j : ℕ, A < (2:ℝ)^j := by
  obtain ⟨j,hj⟩ := exists_nat_gt A
  exact ⟨j,hj.trans_le (by linarith [carrier_two_pow_nat_ge j])⟩

/-- The exact positive tail used before the dyadic construction. -/
theorem carrier_positive_strict_tail {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) (hn : CarrierNoPolynomialTail f) :
    ∃ a : ℝ, 1 ≤ a ∧ 0 < f a ∧ f 0 < f a ∧ StrictMonoOn f (Ici a) := by
  let C := max 0 (max (f 0) (f 1)) + 1
  have hC : 0 < C := by unfold C; linarith [le_max_left 0 (max (f 0) (f 1))]
  obtain ⟨a,ha,hfa⟩ := hn C 0 hC
  simp only [pow_zero,mul_one] at hfa
  have hC0 : f 0 < C := by unfold C; linarith [le_max_left (f 0) (f 1),le_max_right 0 (max (f 0) (f 1))]
  have hmax : max (f 0) (f 1) < C := by unfold C; linarith [le_max_right 0 (max (f 0) (f 1))]
  have ha1 : 1 < a := by
    by_contra! h
    have hmem : a ∈ segment ℝ (0:ℝ) 1 := by
      rw [segment_eq_Icc (by norm_num : (0:ℝ)≤1)]
      exact ⟨ha,h⟩
    exact (not_lt_of_ge (hf.le_on_segment (mem_univ _) (mem_univ _) hmem)) (hmax.trans hfa)
  exact ⟨a,ha1.le,hC.trans hfa,hC0.trans hfa,
    by simpa using hf.strictMonoOn (mem_univ (0:ℝ)) (show 0<a by linarith) (hC0.trans hfa)⟩

/-- Exact dyadic inverse levels (f(x_j)=2^{m_0+j}); writing the
initial power as (A) merely shifts the starting integer. -/
theorem carrier_dyadic_inverse_levels {f : ℝ → ℝ}
    (hcont : Continuous f) (hf : ConvexOn ℝ univ f)
    (hn : CarrierNoPolynomialTail f) :
    ∃ (a : ℝ) (m₀ : ℕ) (x : ℕ → ℝ),
      1 ≤ a ∧ 0 < f a ∧ StrictMonoOn f (Ici a) ∧
      (∀ j, a ≤ x j) ∧ StrictMono x ∧
      (∀ j, f (x j) = (2:ℝ)^m₀*(2:ℝ)^j) ∧
      (∀ R : ℝ, ∃ j, R < x j) ∧
      (∀ j, carrierDyadicWidth x (j+1) ≤ 2*carrierDyadicWidth x j) := by
  classical
  obtain ⟨a,ha,hfa,hf0a,hmono⟩ := carrier_positive_strict_tail hf hn
  obtain ⟨m₀,hm₀⟩ := carrier_exists_two_pow_gt (max 1 (f a))
  let A : ℝ := 2^m₀
  have hA : 1 ≤ A := (le_max_left 1 (f a)).trans hm₀.le
  have hAf : f a < A := (le_max_right _ _).trans_lt hm₀
  have hlevel (j : ℕ) : ∃ u : ℝ, a ≤ u ∧ f u=A*(2:ℝ)^j := by
    let L : ℝ := A*(2:ℝ)^j
    have hLA : A ≤ L := by
      dsimp [L]
      simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ)≤2) : 1≤(2:ℝ)^j) (show 0≤A by linarith)
    have hL : 0 < L := by linarith
    obtain ⟨b,hb,hfb⟩:=hn L 0 hL
    simp only [pow_zero,mul_one] at hfb
    have hab : a ≤ b := by
      by_contra! hab'
      have hmem : b ∈ segment ℝ (0:ℝ) a := by
        rw [segment_eq_Icc (show 0≤a by linarith)]
        exact ⟨hb,hab'.le⟩
      have h := hf.le_on_segment (mem_univ _) (mem_univ _) hmem
      rw [max_eq_right hf0a.le] at h
      linarith [hAf.trans_le hLA]
    obtain ⟨u,hu,hfu⟩ := intermediate_value_Icc hab hcont.continuousOn
      (show L ∈ Icc (f a) (f b) from ⟨(hAf.trans_le hLA).le,hfb.le⟩)
    exact ⟨u,hu.1,hfu⟩
  choose x hx hfx using hlevel
  have hxmono : StrictMono x := by
    intro i j hij
    have hpow : (2:ℝ)^i < (2:ℝ)^j :=
      pow_lt_pow_right₀ (by norm_num) hij
    have hlt : f (x i) < f (x j) := by
      rw [hfx,hfx]
      exact mul_lt_mul_of_pos_left hpow (by linarith)
    by_contra! h
    exact (not_le_of_gt hlt) (hmono.monotoneOn (hx j) (hx i) h)
  have hxu (R : ℝ) : ∃ j, R < x j := by
    let R' := max R a
    obtain ⟨j,hj⟩ := carrier_exists_two_pow_gt (f R')
    have hmul : (2:ℝ)^j ≤ A*(2:ℝ)^j := by
      simpa using mul_le_mul_of_nonneg_right hA (show 0≤(2:ℝ)^j by positivity)
    have hlt : f R' < f (x j) := by rw [hfx]; exact hj.trans_le hmul
    have hR' : a ≤ R' := le_max_right _ _
    have hl : R' < x j := by
      by_contra! h
      exact (not_le_of_gt hlt) (hmono.monotoneOn (hx j) hR' h)
    exact ⟨j,(le_max_left _ _).trans_lt hl⟩
  refine ⟨a,m₀,x,ha,hfa,hmono,hx,hxmono,hfx,hxu,?_⟩
  intro j
  let d := carrierDyadicWidth x
  let L : ℝ := A*(2:ℝ)^j
  have hL : 0<L := by dsimp [L]; positivity
  have hj : x j < x (j+1) := hxmono (Nat.lt_succ_self j)
  have hj' : x (j+1) < x (j+2) := hxmono (by omega)
  have hd : 0 < d j := sub_pos.mpr hj
  have hd' : 0 < d (j+1) := sub_pos.mpr hj'
  have hsecant := hf.slope_mono_adjacent (mem_univ (x j)) (mem_univ (x (j+2))) hj hj'
  have hleft : f (x (j+1))-f (x j)=L:=by rw [hfx,hfx,pow_succ]; dsimp [L];ring
  have hright : f (x (j+2))-f (x (j+1))=2*L:=by
    rw [hfx,hfx,show j+2=j+1+1 by omega,pow_succ,pow_succ]
    dsimp [L];ring
  rw [hleft,hright] at hsecant
  change L/d j ≤ (2*L)/d (j+1) at hsecant
  have h := (div_le_div_iff₀ hd hd').mp hsecant
  exact (mul_le_mul_iff_right₀ hL).mp (h.trans_eq (by dsimp [d]; ring))

#print axioms carrier_positive_strict_tail
#print axioms carrier_dyadic_inverse_levels
end Wigner.NegativeCorrection
