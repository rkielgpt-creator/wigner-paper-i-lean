module
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.SqrtDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Removing the two ends of a planar chord

One-variable part of the bounded planar paper, `strip.tex` (bp:continuation),
lines 99-120 at fb938a45a05cf407450a491dd586f16e5bdfae40. The argument
uses the symmetric power sums directly, including at a double root. We fix
the direction. The annular contour construction is a separate input.
-/

open Set Filter
open scoped Topology
noncomputable section
namespace Wigner.Strip.Chord

/-- Quarter of the discriminant, computed without ordering the two ordinates. -/
def discr (s₁ s₂ : ℂ → ℂ) (z : ℂ) : ℂ := (2 * s₂ z - s₁ z ^ 2) / 4

/-- The two endpoint factors with the sign chosen for the real interval. -/
def weight (a b z : ℂ) : ℂ := (z - a) * (b - z)

/-- The extension uses complex derivatives at the exceptional points. -/
def quotient (D : ℂ → ℂ) (a b z : ℂ) : ℂ := -dslope (dslope D a) b z

/-- The principal square root, normalized to be 1 on the circular model. -/
def factor (D : ℂ → ℂ) (a b z : ℂ) : ℂ := Complex.sqrt (quotient D a b z)

variable {V : Set ℂ} {D s₁ s₂ : ℂ → ℂ} {a b z u v : ℂ} {η : ℝ}

lemma discr_eq (h₁ : s₁ z = u + v) (h₂ : s₂ z = u ^ 2 + v ^ 2) :
    discr s₁ s₂ z = (u - v) ^ 2 / 4 := by
  rw [discr, h₁, h₂]
  ring

lemma discr_double (h₁ : s₁ z = u + u) (h₂ : s₂ z = u ^ 2 + u ^ 2) :
    discr s₁ s₂ z = 0 := by
  rw [discr_eq h₁ h₂, sub_self]
  norm_num

lemma discr_differentiable (h₁ : DifferentiableOn ℂ s₁ V) (h₂ : DifferentiableOn ℂ s₂ V) :
    DifferentiableOn ℂ (discr s₁ s₂) V :=
  ((h₂.const_mul 2).sub (h₁.pow 2)).div_const 4

lemma quotient_differentiable (ha : V ∈ 𝓝 a) (hb : V ∈ 𝓝 b)
    (hD : DifferentiableOn ℂ D V) : DifferentiableOn ℂ (quotient D a b) V :=
  ((Complex.differentiableOn_dslope hb).mpr
    ((Complex.differentiableOn_dslope ha).mpr hD)).neg

/-- Both singularities have been removed. This identity includes the endpoints. -/
theorem split (hab : a ≠ b) (hDa : D a = 0) (hDb : D b = 0) (z : ℂ) :
    D z = weight a b z * quotient D a b z := by
  have h (w : ℂ) : (w - a) * dslope D a w = D w :=
    sub_smul_dslope_of_zero hDa w
  have h' : dslope D a b = 0 :=
    (mul_eq_zero.mp ((h b).trans hDb)).resolve_left (sub_ne_zero.mpr hab.symm)
  have h'' : (z - b) * dslope (dslope D a) b z = dslope D a z :=
    sub_smul_dslope_of_zero h' z
  rw [← h z, ← h'', weight, quotient]
  ring

lemma quotient_eq_div (hab : a ≠ b) (hDa : D a = 0) (hDb : D b = 0)
    (hza : z ≠ a) (hzb : z ≠ b) :
    quotient D a b z = D z / ((z - a) * (b - z)) := by
  rw [eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hza) (sub_ne_zero.mpr hzb.symm)),
    split hab hDa hDb z, weight, mul_comm]

/-- Uniform control is needed only on the frontier, away from the two zeros. -/
theorem quotient_close (hV : IsOpen V) (hbd : Bornology.IsBounded V)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hD : DifferentiableOn ℂ D (closure V)) (hDa : D a = 0) (hDb : D b = 0)
    (hfront : ∀ w ∈ frontier V, ‖D w - weight a b w‖ ≤ η * ‖weight a b w‖)
    (hz : z ∈ closure V) :
    ‖quotient D a b z - 1‖ ≤ η := by
  have hq := quotient_differentiable (mem_of_superset (hV.mem_nhds ha) subset_closure)
    (mem_of_superset (hV.mem_nhds hb) subset_closure) hD
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hbd
    (hq.sub_const 1).diffContOnCl ?_ hz
  intro w hw
  have hw' := (hV.frontier_eq ▸ hw : w ∈ closure V \ V).2
  have hw₀ : 0 < ‖weight a b w‖ := norm_pos_iff.mpr <|
    mul_ne_zero (sub_ne_zero.mpr (show w ≠ a from fun e => hw' (e.symm ▸ ha)))
      (sub_ne_zero.mpr (show b ≠ w from fun e => hw' (e ▸ hb)))
  apply le_of_mul_le_mul_right _ hw₀
  rw [← norm_mul, sub_mul, one_mul, mul_comm, ← split hab hDa hDb w]
  exact hfront w hw

lemma factor_sq (D : ℂ → ℂ) (a b z : ℂ) :
    factor D a b z ^ 2 = quotient D a b z := by
  rw [factor, Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

private lemma re_pos_of_near {w : ℂ} (h : ‖w - 1‖ < 1) : 0 < w.re := by
  have h' := Complex.re_le_norm (1 - w)
  rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at h'
  linarith

/-- The principal branch introduces no loss in the perturbation constant. -/
lemma factor_dist (D : ℂ → ℂ) (a b z : ℂ) :
    ‖factor D a b z - 1‖ ≤ ‖quotient D a b z - 1‖ := by
  have hp : 0 ≤ (factor D a b z).re := by
    rw [factor, Complex.sqrt, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hone : 1 ≤ ‖factor D a b z + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    linarith
  calc
    _ ≤ ‖factor D a b z - 1‖ * ‖factor D a b z + 1‖ :=
      le_mul_of_one_le_right (norm_nonneg _) hone
    _ = _ := by rw [← norm_mul, mul_comm, ← sq_sub_sq, one_pow, factor_sq]

/-- The full one-variable conclusion, including simplicity and uniqueness
of the endpoint zeros in the chosen neighborhood. -/
structure Continuation (D : ℂ → ℂ) (a b : ℂ) (V : Set ℂ) (η : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ (factor D a b) V
  identity : ∀ z : ℂ, D z = weight a b z * factor D a b z ^ 2
  close : ∀ z ∈ closure V, ‖factor D a b z - 1‖ ≤ η
  positive : ∀ z ∈ closure V, 0 < (factor D a b z).re
  simple_left : deriv D a ≠ 0
  simple_right : deriv D b ≠ 0

lemma Continuation.zeros (h : Continuation D a b V η) (hz : z ∈ closure V) :
    D z = 0 ↔ z = a ∨ z = b := by
  have hf : factor D a b z ≠ 0 := by
    intro e
    have ht := h.positive z hz
    rw [e, Complex.zero_re] at ht
    exact lt_irrefl _ ht
  simp [h.identity z, weight, mul_eq_zero, sub_eq_zero, hf, eq_comm (a := z) (b := b)]

private lemma deriv_at_endpoints (hab : a ≠ b) (hDa : D a = 0) (hDb : D b = 0)
    (hq : DifferentiableAt ℂ (quotient D a b) z) :
    deriv D z = (b - z - (z - a)) * quotient D a b z +
      weight a b z * deriv (quotient D a b) z := by
  have he : D = weight a b * quotient D a b := funext (split hab hDa hDb)
  have hw : HasDerivAt (weight a b) (b - z - (z - a)) z := by
    unfold weight
    simpa [Pi.mul_def, sub_eq_add_neg] using
      (((hasDerivAt_id' z).sub_const a).mul ((hasDerivAt_id' z).const_sub b))
  exact (congrArg (fun f => deriv f z) he).trans (hw.mul hq.hasDerivAt).deriv

/-- The maximum principle controls the regularized quotient. Its image
stays in the right half-plane, so the principal square root is analytic. -/
theorem continuation_of_frontier (hV : IsOpen V) (hbd : Bornology.IsBounded V)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b)
    (hD : DifferentiableOn ℂ D (closure V)) (hDa : D a = 0) (hDb : D b = 0)
    (hfront : ∀ w ∈ frontier V, ‖D w - weight a b w‖ ≤ η * ‖weight a b w‖)
    (hη : η < 1) : Continuation D a b V η := by
  have hq := quotient_differentiable (hV.mem_nhds ha) (hV.mem_nhds hb)
    (hD.mono subset_closure)
  have hclose (z : ℂ) (hz : z ∈ closure V) :=
    quotient_close hV hbd ha hb hab hD hDa hDb hfront hz
  have hpos (z : ℂ) (hz : z ∈ V) : 0 < (quotient D a b z).re :=
    re_pos_of_near ((hclose z (subset_closure hz)).trans_lt hη)
  have hne (z : ℂ) (hz : z ∈ V) : quotient D a b z ≠ 0 := by
    intro e
    have h := hpos z hz
    rw [e, Complex.zero_re] at h
    exact lt_irrefl _ h
  have hfactor (z : ℂ) (hz : z ∈ closure V) :=
    (factor_dist D a b z).trans (hclose z hz)
  refine ⟨?_, ?_, hfactor, fun z hz => re_pos_of_near ((hfactor z hz).trans_lt hη), ?_, ?_⟩
  · exact (Complex.differentiableOn_sqrt.comp hq (fun w hw => Or.inl
      (hpos w hw))).analyticOnNhd hV
  · intro w
    rw [factor_sq, ← split hab hDa hDb]
  · rw [deriv_at_endpoints hab hDa hDb (hq.differentiableAt (hV.mem_nhds ha))]
    simpa [weight] using mul_ne_zero (sub_ne_zero.mpr hab.symm) (hne _ ha)
  · rw [deriv_at_endpoints hab hDa hDb (hq.differentiableAt (hV.mem_nhds hb))]
    simp [weight, hne _ hb, sub_ne_zero.mpr hab]

#print axioms discr_eq
#print axioms quotient_differentiable
#print axioms split
#print axioms quotient_eq_div
#print axioms quotient_close
#print axioms continuation_of_frontier
#print axioms Continuation.zeros

end Wigner.Strip.Chord
