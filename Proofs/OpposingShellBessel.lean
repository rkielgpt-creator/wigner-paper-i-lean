module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {A B : ι → E →L[ℂ] E} {C D M : ℝ}

/-- Uniform finite-square-sum bound for an analysis family. -/
structure Bessel (A : ι → E →L[ℂ] E) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  square : ∀ (s : Finset ι) (x : E), ∑ i ∈ s, ‖A i x‖^2 ≤ (C*‖x‖)^2

theorem Bessel.root (h : Bessel A C) (s : Finset ι) (x : E) :
    √(∑ i ∈ s, ‖A i x‖^2) ≤ C*‖x‖ :=
  (Real.sqrt_le_sqrt (h.square s x)).trans_eq
    (Real.sqrt_sq (mul_nonneg h.nonneg (norm_nonneg _)))

theorem Bessel.reindex (h : Bessel A C) {u : κ → ι} (hu : Function.Injective u) :
    Bessel (fun k => A (u k)) C := by
  classical
  refine ⟨h.nonneg,?_⟩
  intro s x
  simpa only [Finset.sum_image hu.injOn] using h.square (s.image u) x

/-- The second analysis can depend on the first index. -/
theorem Bessel.stack (h : Bessel A C) {P : ι → κ → E →L[ℂ] E}
    (hp : ∀ i, Bessel (P i) D) (hd : 0 ≤ D) :
    Bessel (fun p : ι × κ => (P p.1 p.2).comp (A p.1)) (D*C) := by
  classical
  refine ⟨mul_nonneg hd h.nonneg,?_⟩
  intro s x
  have hs : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun p h => Finset.mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  simp only [ContinuousLinearMap.comp_apply]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [sum_product]
  refine (sum_le_sum (fun i _ => (hp i).square (s.image Prod.snd) (A i x))).trans ?_
  simp only [mul_pow,← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_pow] using h.square (s.image Prod.fst) x)
    (sq_nonneg _)

theorem Bessel.after (h : Bessel A C) {T : ι → E →L[ℂ] E}
    (hD : 0 ≤ D) (ht : ∀ i, ‖T i‖ ≤ D) :
    Bessel (fun i => (T i).comp (A i)) (D*C) := by
  refine ⟨mul_nonneg hD h.nonneg,?_⟩
  intro s x
  calc
    _ ≤ ∑ i ∈ s, (D*‖A i x‖)^2 := sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((T i).le_of_opNorm_le (ht i) _) _
    _ = D^2 * ∑ i ∈ s, ‖A i x‖^2 := by simp only [mul_pow,Finset.mul_sum]
    _ ≤ D^2 * (C*‖x‖)^2 := mul_le_mul_of_nonneg_left (h.square _ _) (sq_nonneg _)
    _ = _ := by ring

end Flandrin.OpposingShell
