module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Negative squares of finite Gram matrices

OUR-ADAPTATION of Ryan Kielhorn's private Wigner project proof in
`2026-12-25-wigner-epigraph-infinite-index-rigidity.md`, §2
(OUR-ORIGINAL-SYNTHESIS). We use the linear-first convention. For Hermitian
matrices the real-part tests below are the usual negative-definite tests.
The proofs also work with the real part of a general complex quadratic form.
-/

namespace Flandrin
noncomputable section
open Filter
open scoped ComplexConjugate Topology

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] {k : ℕ}

/-- The real part of the quadratic form on the given coefficient vector. -/
def gramEval (A : ι → ι → ℂ) (u : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, u i * conj (u j) * A i j).re

/-- The Gram matrix on the linear combinations given by rows of `C`. -/
def gramCongr (A : ι → ι → ℂ) (C : κ → ι → ℂ) (a b : κ) : ℂ :=
  ∑ i, ∑ j, C a i * conj (C b j) * A i j

/-- Strict negativity on all nonzero vectors, allowing an empty index type. -/
def StrictNegGram (A : ι → ι → ℂ) : Prop :=
  ∀ u : ι → ℂ, u ≠ 0 → gramEval A u < 0

/-- No family of `k + 1` linear combinations has negative-definite Gram.
Strict negativity itself rules out a nonzero relation on the family. -/
def AtMostNegSquares (k : ℕ) (A : ι → ι → ℂ) : Prop :=
  ∀ C : Fin (k + 1) → ι → ℂ, ¬ StrictNegGram (gramCongr A C)

private theorem sum4_shuffle (f : κ → κ → ι → ι → ℂ) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  calc
    _ = ∑ a, ∑ i, ∑ b, ∑ j, f a b i j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, ∑ j, f a b i j := Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ j, ∑ b, f a b i j := Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A second change of coefficients is a single change on the original list. -/
theorem gramCongr_comp (A : ι → ι → ℂ) (C : κ → ι → ℂ) (D : μ → κ → ℂ) :
    gramCongr (gramCongr A C) D = gramCongr A (fun x i => ∑ a, D x a * C a i) := by
  funext x y
  unfold gramCongr
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_shuffle]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ac_rfl

/-- Arbitrary rectangular congruences cannot increase negative index. -/
theorem AtMostNegSquares.congr {A : ι → ι → ℂ} (h : AtMostNegSquares k A)
    (C : κ → ι → ℂ) : AtMostNegSquares k (gramCongr A C) := by
  intro D
  rw [gramCongr_comp]
  exact h _

/-- Diagonal rescaling, including the real Gaussian carrier factors. -/
theorem AtMostNegSquares.diag {A : ι → ι → ℂ} (h : AtMostNegSquares k A) (d : ι → ℝ) :
    AtMostNegSquares k (fun i j => (d i : ℂ) * (d j : ℂ) * A i j) := by
  classical
  let C (i j : ι) : ℂ := if i = j then d i else 0
  have hd : gramCongr A C = (fun i j => (d i : ℂ) * (d j : ℂ) * A i j) := by
    funext i j
    simp [gramCongr, C, apply_ite, ite_mul]
  rw [← hd]
  exact h.congr C

/-- Remove a positive scalar, in particular the common factor `1 / √π` in
the entrywise limit of the rescaled real Gaussian carrier matrices. -/
theorem AtMostNegSquares.of_pos_mul {A : ι → ι → ℂ} {r : ℝ} (hr : 0 < r)
    (h : AtMostNegSquares k (fun i j => (r : ℂ) * A i j)) : AtMostNegSquares k A := by
  intro C hC
  apply h C
  intro u hu
  have he : gramEval (gramCongr (fun i j => (r : ℂ) * A i j) C) u =
      r * gramEval (gramCongr A C) u := by
    have hm (a b : Fin (k + 1)) :
        gramCongr (fun i j => (r : ℂ) * A i j) C a b = (r : ℂ) * gramCongr A C a b := by
      simp only [gramCongr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    unfold gramEval
    simp_rw [hm, mul_left_comm _ (r : ℂ), ← Finset.mul_sum]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [he]
  exact mul_neg_of_pos_of_neg hr (hC u hu)

theorem gramEval_smul (A : ι → ι → ℂ) (r : ℝ) (u : ι → ℂ) :
    gramEval A (r • u) = r ^ 2 * gramEval A u := by
  have h : (∑ i, ∑ j, (r • u) i * conj ((r • u) j) * A i j) =
      (↑(r ^ 2) : ℂ) * ∑ i, ∑ j, u i * conj (u j) * A i j := by
    simp_rw [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      Complex.ofReal_pow, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ac_rfl
  unfold gramEval
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Strict negativity on the compact unit sphere suffices by homogeneity. -/
theorem strictNegGram_of_sphere {A : ι → ι → ℂ}
    (h : ∀ u ∈ Metric.sphere (0 : ι → ℂ) 1, gramEval A u < 0) : StrictNegGram A := by
  intro u hu
  have hn := norm_pos_iff.mpr hu
  have hs : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hv := h _ hs
  rw [gramEval_smul] at hv
  exact neg_of_mul_neg_right hv (sq_nonneg _)

theorem continuous_gramEval :
    Continuous (fun p : (ι → ι → ℂ) × (ι → ℂ) => gramEval p.1 p.2) := by
  unfold gramEval
  apply Complex.continuous_re.comp
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply i).comp continuous_snd).mul
    ((continuous_apply j).comp continuous_snd).conj).mul
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))

/-- Openness of strict negativity. Compactness makes the neighborhood of
the matrix independent of the unit vector. -/
theorem StrictNegGram.eventually {A : ι → ι → ℂ} (h : StrictNegGram A) :
    ∀ᶠ B in 𝓝 A, StrictNegGram B := by
  have hs : ∀ᶠ B in 𝓝 A, ∀ u ∈ Metric.sphere (0 : ι → ℂ) 1, gramEval B u < 0 := by
    apply (isCompact_sphere (0 : ι → ℂ) 1).eventually_forall_of_forall_eventually
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    exact continuous_gramEval.continuousAt.eventually_lt_const (h u hu0)
  exact hs.mono fun _ hB => strictNegGram_of_sphere hB

omit [Fintype κ] in
/-- Entrywise convergence is preserved by a fixed finite congruence. -/
theorem tendsto_gramCongr {α : Type*} {l : Filter α} {B : α → ι → ι → ℂ}
    {A : ι → ι → ℂ} (h : ∀ i j, Tendsto (fun t => B t i j) l (𝓝 (A i j)))
    (C : κ → ι → ℂ) : Tendsto (fun t => gramCongr (B t) C) l (𝓝 (gramCongr A C)) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  unfold gramCongr
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact tendsto_const_nhds.mul (h i j)

/-- An entrywise limit on a fixed finite list preserves the upper bound on
negative squares. The argument uses a *single* putative violating family at
the limit and needs no spectral gap hypothesis on the approximating matrices. -/
theorem AtMostNegSquares.of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {B : α → ι → ι → ℂ} {A : ι → ι → ℂ}
    (h : ∀ i j, Tendsto (fun t => B t i j) l (𝓝 (A i j)))
    (hb : ∀ᶠ t in l, AtMostNegSquares k (B t)) : AtMostNegSquares k A := by
  intro C hC
  obtain ⟨t, ht, htC⟩ := (hb.and ((tendsto_gramCongr h C).eventually hC.eventually)).exists
  exact ht C htC

#print axioms AtMostNegSquares.congr
#print axioms AtMostNegSquares.diag
#print axioms AtMostNegSquares.of_pos_mul
#print axioms AtMostNegSquares.of_tendsto

end
end Flandrin
