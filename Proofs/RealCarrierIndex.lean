module
public import NegativeCount
public import CarrierSchwartz
public import SchwartzSubgraph

@[expose] public section

/-!
# Negative squares on the positive real axis

OUR-ADAPTATION by Ryan Kielhorn's Wigner team of Paper I, unbounded.tex
lines 259-306. This is the first part of ub:kernel, before continuation.
It starts from the index on the Schwartz form and the entire extension.
-/
noncomputable section
namespace Wigner.NegativeCorrection
open Real Filter Topology Flandrin Matrix
open scoped SchwartzMap ComplexConjugate
variable {ι : Type*} {F : ℂ → ℂ} {k : ℕ}

def realGram (F : ℂ → ℂ) (x : ℝ) (m : ι → ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => carrierKernel F x (m i) (m j)

theorem realGram_isHermitian (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0) (x : ℝ) {m : ι → ℝ} (hm : ∀ i, 0 < m i) :
    (realGram F x m).IsHermitian := by
  apply Matrix.ext
  intro i j
  change conj (carrierKernel F x (m j) (m i)) = carrierKernel F x (m i) (m j)
  have hl := (tendsto_centeredCarrier hF hr x (hm j) (hm i)).conj
  rw [map_mul, Complex.conj_ofReal] at hl
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (show (1 / √π : ℝ) ≠ 0 by positivity))
  refine tendsto_nhds_unique (hl.congr ?_) (tendsto_centeredCarrier hF hr x (hm i) (hm j))
  intro σ
  obtain ⟨u,hu⟩ := centeredCarrier_schwartz σ x (m i)
  obtain ⟨v,hv⟩ := centeredCarrier_schwartz σ x (m j)
  rw [← hu, ← hv, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    mul_comm (rowScale σ (m j) : ℂ), ← subgraphForm_apply (fun q : ℝ => (F q).re) v u,
    ← subgraphForm_apply (fun q : ℝ => (F q).re) u v, ← subgraphForm_hermitian]

variable [Fintype ι]

theorem realGram_negative_squares (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    (x : ℝ) {m : ι → ℝ} (hm : ∀ i, 0 < m i) :
    AtMostNegSquares k (realGram F x m) := by
  choose v hv using fun (σ : ℝ) (i : ι) => centeredCarrier_schwartz σ x (m i)
  refine hk.carrier_limit (l := 𝓝[>] (0 : ℝ)) v (fun σ i => rowScale σ (m i))
    (show (0:ℝ) < 1 / √π by positivity) ?_
  intro i j
  simp only [subgraphForm_apply, hv, realGram, Matrix.of_apply]
  exact tendsto_centeredCarrier hF hr x (hm i) (hm j)

theorem realGram_negative_count [DecidableEq ι] (hF : Differentiable ℂ F)
    (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    (x : ℝ) {m : ι → ℝ} (hm : ∀ i, 0 < m i) :
    Fintype.card {i : ι // (realGram_isHermitian hF hr x hm).eigenvalues i < 0} ≤ k :=
  (realGram_negative_squares hF hr hk x hm).count (realGram_isHermitian hF hr x hm)

#print axioms realGram_isHermitian
#print axioms realGram_negative_squares
#print axioms realGram_negative_count
end Wigner.NegativeCorrection
