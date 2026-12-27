module
public import IndexLimit
public import CarrierDifferences

@[expose] public section

/-!
# Negative squares on a disk from positive real samples

OUR-ADAPTATION of Ryan Kielhorn's Wigner project proof in
`2026-12-25-wigner-epigraph-infinite-index-rigidity.md`, §2, as used in
Paper I, unbounded.tex 325–336. The power series for `K` has two
independent variables. The Gram matrix conjugates the second argument.
-/

namespace Wigner.NegativeCorrection
open Filter Flandrin
open scoped Topology ComplexConjugate

variable {K : ℂ → ℂ → ℂ} {c : ℕ → ℕ → ℂ} {b : ℝ} {k : ℕ}
  (hb : 0 < b)
  (hc : ∀ z w : ℂ, ‖z - (b : ℂ)‖ < b → ‖w - (b : ℂ)‖ < b →
    HasSum (fun p : ℕ × ℕ => c p.1 p.2 * (z - (b : ℂ)) ^ p.1 * (w - (b : ℂ)) ^ p.2)
      (K z w))
  (hreal : ∀ (N : ℕ) (m : Fin (N + 1) → ℝ), (∀ i, 0 < m i) →
    AtMostNegSquares k (fun i j => K (m i) (m j)))

include hb hc hreal in
/-- The same real forward differences in the two slots give a congruence
of each positive-sample matrix. Their limit is the coefficient matrix
through order `N` in each variable. -/
theorem coefficient_negative_squares (N : ℕ) :
    AtMostNegSquares k (fun i j : Fin (N + 1) => c i.val j.val) := by
  let sample (h : ℝ) (a : Fin (N + 1)) := b + a.val * h
  let D (h : ℝ) (i a : Fin (N + 1)) := carrierDiffWeight h i.val a.val
  refine AtMostNegSquares.of_tendsto (l := 𝓝[>] (0 : ℝ))
    (B := fun h => gramCongr (fun a d => K (sample h a) (sample h d)) (D h)) ?_ ?_
  · intro i j
    simpa only [gramCongr, sample, D, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_natCast] using tendsto_carrierDiff hb hc N i.val j.val i.is_le j.is_le
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h := hh
    exact (hreal N (sample h) (fun a => add_pos_of_pos_of_nonneg hb
      (mul_nonneg (Nat.cast_nonneg _) hpos.le))).congr (D h)

variable {ι : Type*} (z : ι → ℂ) (hz : ∀ i, ‖z i - (b : ℂ)‖ < b)

include hc hz in
/-- Equal-order rectangular partial sums are cofinal in the finite subsets
of `ℕ × ℕ`. Their evaluation is a rectangular Gram congruence. -/
private theorem tendsto_taylor_gramCongr (s t : ι) :
    Tendsto (fun N : ℕ => gramCongr (fun i j : Fin (N + 1) => c i.val j.val)
      (fun a i => (z a - (b : ℂ)) ^ i.val) s t) atTop (𝓝 (K (z s) (conj (z t)))) := by
  have hw : ‖conj (z t) - (b : ℂ)‖ < b := by
    rw [← Complex.conj_ofReal b, ← map_sub, Complex.norm_conj]
    exact hz t
  have ht := (hc (z s) (conj (z t)) (hz s) hw).comp (tendsto_finsetProd_atTop.comp
    (tendsto_atTop_diagonal.comp (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))))
  refine ht.congr fun N => ?_
  simp only [Function.comp_apply, Finset.sum_product, ← Fin.sum_univ_eq_sum_range,
    gramCongr, map_pow, map_sub, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ac_rfl

include hb hc hreal hz in
/-- The positive-real index bound extends to every finite list in the
disk of center `b` and radius `b`, including lists with repetitions. -/
theorem kernel_negative_squares [Fintype ι] :
    AtMostNegSquares k (fun i j => K (z i) (conj (z j))) := by
  refine AtMostNegSquares.of_tendsto (tendsto_taylor_gramCongr hc z hz) ?_
  exact Eventually.of_forall fun N =>
    (coefficient_negative_squares hb hc hreal N).congr (fun a i => (z a - (b : ℂ)) ^ i.val)

#print axioms coefficient_negative_squares
#print axioms kernel_negative_squares
end Wigner.NegativeCorrection
