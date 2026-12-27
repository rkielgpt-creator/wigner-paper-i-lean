module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual directional derivative means the ordinary derivative of a line
restriction, not a formal polynomial coefficient. -/
def analyticLineDerivativeDot (n : ℕ) (f : E → ℝ) (x v : E) : ℝ :=
  iteratedDeriv n (fun t : ℝ => f (x + t • v)) 0

/-- At an analytic point the real line derivative is the diagonal of the
actual iterated Fréchet derivative. No local-to-global differentiability
extension is needed: both are evaluated using the same local power series. -/
theorem analytic_line_derivative_eq_diagonal_dot {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (n : ℕ) (v : E) :
    analyticLineDerivativeDot n f x v =
      iteratedFDeriv ℝ n f x (fun _ : Fin n => v) := by
  classical
  obtain ⟨p,r,hp⟩ := hf
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have ht : HasFPowerSeriesOnBall (fun z : E => f (z + x)) p (L (0 : ℝ)) r := by
    simpa only [map_zero,sub_neg_eq_add,add_neg_cancel] using hp.comp_sub (-x)
  have hl := ht.compContinuousLinearMap (u := L)
  have hEq : (fun z : E => f (z + x)) ∘ L =
      (fun t : ℝ => f (x + t • v)) := by
    funext t
    simp [L,add_comm]
  rw [hEq] at hl
  unfold analyticLineDerivativeDot
  calc
    iteratedDeriv n (fun t : ℝ => f (x + t • v)) 0 =
        ∑ σ : Equiv.Perm (Fin n),
          (p.compContinuousLinearMap L) n (fun i => (fun _ : Fin n => (1 : ℝ)) (σ i)) := by
      rw [iteratedDeriv_eq_iteratedFDeriv,
        hl.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n => (1 : ℝ))]
    _ = ∑ σ : Equiv.Perm (Fin n), p n (fun i => (fun _ : Fin n => v) (σ i)) := by
      apply Finset.sum_congr rfl
      intro σ _
      change (p.compContinuousLinearMap L) n (fun _ : Fin n => (1 : ℝ)) =
        p n (fun _ : Fin n => v)
      rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
      have hconst : L ∘ (fun _ : Fin n => (1 : ℝ)) = (fun _ : Fin n => v) := by
        funext i
        change L 1 = v
        simp [L]
      rw [hconst]
    _ = iteratedFDeriv ℝ n f x (fun _ : Fin n => v) :=
      (hp.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n => v)).symm

/-- An analytic scalar function nonzero somewhere on a preconnected set has
a nonzero diagonal derivative at every point of the set. This follows from
the actual local power-series identity, even when a chosen multilinear
series is not symmetric, and the analytic identity theorem. -/
theorem analytic_nonzero_some_diagonal_dot {U : Set E} {f : E → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U) {x : E} (hx : x ∈ U)
    (hnonzero : ∃ z ∈ U, f z ≠ 0) :
    ∃ n : ℕ, ∃ v : E, iteratedFDeriv ℝ n f x (fun _ : Fin n => v) ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ (n : ℕ) (v : E),
      iteratedFDeriv ℝ n f x (fun _ : Fin n => v) = 0 := by
    intro n v
    by_contra hn
    exact h ⟨n,v,hn⟩
  obtain ⟨p,r,hp⟩ := hf x hx
  have hdiag : ∀ (n : ℕ) (v : E), p n (fun _ : Fin n => v) = 0 := by
    intro n v
    have hsum := hp.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n => v)
    rw [hz n v] at hsum
    have hm : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        p n (fun _ : Fin n => v) = 0 := by
      simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hsum.symm
    have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr
        (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin n)) ≠ 0)
    exact (mul_eq_zero.mp hm).resolve_left hcard
  have hnear : f =ᶠ[𝓝 x] (0 : E → ℝ) := by
    filter_upwards [hp.eventually_hasSum_sub] with y hy
    have hsum : HasSum (fun _ : ℕ => (0 : ℝ)) (f y) := by
      simpa only [hdiag] using hy
    exact hsum.unique hasSum_zero
  obtain ⟨z,hzU,hzneq⟩ := hnonzero
  exact hzneq (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hx hnear hzU)

/-- A genuine nonzero direction can be chosen of unit length for positive
order. Order zero is allowed without any nontriviality assumption on E,
so the zero-dimensional generated space is not silently excluded. -/
theorem analytic_nonzero_some_unit_line_derivative_dot {U : Set E} {f : E → ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U) {x : E} (hx : x ∈ U)
    (hnonzero : ∃ z ∈ U, f z ≠ 0) :
    ∃ n : ℕ, ∃ v : E, (n = 0 ∨ ‖v‖ = 1) ∧
      analyticLineDerivativeDot n f x v ≠ 0 := by
  obtain ⟨n,v,hv⟩ := analytic_nonzero_some_diagonal_dot hf hU hx hnonzero
  by_cases hn : n = 0
  · refine ⟨n,v,Or.inl hn,?_⟩
    rw [analytic_line_derivative_eq_diagonal_dot (hf x hx) n v]
    exact hv
  · have hv0 : v ≠ 0 := by
      intro he
      apply hv
      exact (iteratedFDeriv ℝ n f x).map_coord_zero
        (m := fun _ : Fin n => v) ⟨0,Nat.pos_of_ne_zero hn⟩ he
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let w : E := ‖v‖⁻¹ • v
    have hunit : ‖w‖ = 1 := by
      calc
        ‖w‖ = |‖v‖⁻¹| * ‖v‖ := by simp only [w,norm_smul,Real.norm_eq_abs]
        _ = 1 := by rw [abs_of_pos (inv_pos.mpr hvpos),inv_mul_cancel₀ hvpos.ne']
    have hwd : iteratedFDeriv ℝ n f x (fun _ : Fin n => w) =
        (‖v‖⁻¹)^n • iteratedFDeriv ℝ n f x (fun _ : Fin n => v) := by
      simpa only [w,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ n f x).map_smul_univ
          (fun _ : Fin n => (‖v‖ : ℝ)⁻¹) (fun _ : Fin n => v)
    refine ⟨n,w,Or.inr hunit,?_⟩
    rw [analytic_line_derivative_eq_diagonal_dot (hf x hx) n w,hwd]
    exact smul_ne_zero (pow_ne_zero n (inv_ne_zero hvpos.ne')) hv

#print axioms analytic_line_derivative_eq_diagonal_dot
#print axioms analytic_nonzero_some_diagonal_dot
#print axioms analytic_nonzero_some_unit_line_derivative_dot

end Wigner.SupplementPV.AnalyticWordControlDot
