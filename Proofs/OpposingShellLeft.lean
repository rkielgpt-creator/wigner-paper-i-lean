module
public import OpposingShellDouble
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

variable {Q D F : ℤ → Symbol X} {P : ℤ → ℤ → Symbol X}

/-- A norm-one bound and commutation with the matching output shell
suffice. In particular the Fourier symbol may depend on the angle. -/
structure Left (B : ℤ → Operator X) (Q : ℤ → Symbol X) : Prop where
  bound : ∀ q, ‖B q‖ ≤ 1
  commute : ∀ q, (B q).comp (freqOp (Q q)) = (freqOp (Q q)).comp (B q)

variable {B : ℤ → Operator X}

theorem Left.identity (Q : ℤ → Symbol X) :
    Left (fun _ => ContinuousLinearMap.id ℂ (Data X)) Q := by
  refine ⟨fun _ => ?_,fun _ => by rw [id_comp,comp_id]⟩
  exact opNorm_le_bound _ zero_le_one (fun f => by rw [one_mul]; exact le_rfl)

theorem Left.of_symbol (L Q : ℤ → Symbol X) : Left (fun q => freqOp (L q)) Q :=
  ⟨fun q => (L q).norm_cutoff (pl X), fun q => (L q).commute (Q q) (pl X)⟩

def synthesisOp (B : ℤ → Operator X) (Q : ℤ → Symbol X) (q : ℤ) :=
  (B q).comp (freqOp (Q q))

theorem Left.bessel (h : Left B Q) {C : ℝ} (hq : Overlap Q C) :
    Bessel (fun q => adjoint (synthesisOp B Q q)) C :=
  left_multiplier (hq.adjoint (pl X)) h.bound h.commute

def weightedBlock (B : ℤ → Operator X) (Q D : ℤ → Symbol X)
    (P : ℤ → ℤ → Symbol X) (F : ℤ → Symbol X) (x : Key R k) (H : Operator X) :=
  ordered (synthesisOp B Q) (fun j => posOp (D j)) (fun i j => posOp (P i j))
    (fun j => freqOp (F j)) (pair x) H

theorem weighted_double (hR : 0 < R) (h : Supports R w Q D P F)
    (hB : Left B Q) (s : Finset (Key R k)) {H : Key R k → Operator X}
    (hM : 0 ≤ M) (hh : ∀ i ∈ s, ‖H i‖ ≤ M) :
    ‖∑ i ∈ s, weightedBlock B Q D P F i (H i)‖ ≤ ((w:ℝ)+1)^2*M := by
  obtain ⟨a,ha,hq⟩ := h.outputFreq
  obtain ⟨b,hb,hf⟩ := h.inputFreq
  obtain ⟨c,hc,hd⟩ := h.outputPos
  obtain ⟨d,hd',hp⟩ := h.inputPos
  have ht : (1:ℝ) < 2 := by norm_num
  have hQ := hB.bessel (hq.overlap (by positivity) ht)
  have hF := (hf.overlap (by positivity) ht).analysis (pl X)
  let I := LinearIsometryEquiv.refl ℂ (Data X)
  have hD := (hd.overlap hc (by norm_num)).adjoint I
  have hP (j : ℤ) : Bessel (fun i => posOp (P i j)) (overlapFactor w) :=
    ((hp j).overlap (mul_pos (mul_pos hd' (dyadic_pos j)) (sqrt_pos.mpr hR)) ht).analysis I
  have hi := double_sum hQ hD hP (sqrt_nonneg _) hF (pair_injective hR) s hM hh
  have he : overlapFactor w * overlapFactor w = (w:ℝ)+1 := by
    rw [← sq,overlapFactor,Real.sq_sqrt (by positivity)]
  rw [he,show ((w:ℝ)+1)*M*((w:ℝ)+1) = ((w:ℝ)+1)^2*M by ring] at hi
  exact hi

/-- The residual before inserting Q stays absolutely summable even
with arbitrary contracting operators applied at the left. -/
theorem left_error {J G T : ι → E →L[ℂ] E} {ε : ℝ} (s : Finset ι)
    (hJ : ∀ i ∈ s, ‖J i‖ ≤ 1) (hG : ∑ i ∈ s, ‖G i - T i‖ ≤ ε) :
    ‖(∑ i ∈ s, (J i).comp (G i)) - ∑ i ∈ s, (J i).comp (T i)‖ ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hG)
  intro i hi
  rw [← ContinuousLinearMap.comp_sub]
  exact ((J i).opNorm_comp_le _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hJ i hi))

/-- Both estimates on the remainder G consumed in the small-output
reduction, with the same absolute error. -/
theorem remainder_pair (s : Finset ℤ) (hB : Left B Q)
    {G : ℤ → Operator X} {ε : ℝ}
    (he : ∑ q ∈ s, ‖G q - (freqOp (Q q)).comp (G q)‖ ≤ ε)
    (hm : ∀ L : ℤ → Operator X, Left L Q →
      ‖∑ q ∈ s, (synthesisOp L Q q).comp (G q)‖ ≤ M) :
    ‖∑ q ∈ s, G q‖ ≤ M+ε ∧ ‖∑ q ∈ s, (B q).comp (G q)‖ ≤ M+ε := by
  have h (L : ℤ → Operator X) (hl : Left L Q) :
      ‖∑ q ∈ s, (L q).comp (G q)‖ ≤ M+ε := by
    let A := ∑ q ∈ s, (L q).comp (G q)
    let T := ∑ q ∈ s, (synthesisOp L Q q).comp (G q)
    have hh : ‖A - T‖ ≤ ε := by
      have herr := left_error (ι := ℤ) (E := Data X) (J := L) (G := G)
        (T := fun q => (freqOp (Q q)).comp (G q)) (ε := ε) s (fun q _ => hl.bound q) he
      simpa only [A, T, synthesisOp, ContinuousLinearMap.comp_assoc] using herr
    have ha : ‖A‖ ≤ ‖T‖ + ‖A - T‖ := by
      have hn := norm_add_le T (A-T)
      rw [show T+(A-T) = A by abel] at hn
      exact hn
    exact ha.trans (add_le_add (hm L hl) hh)
  exact ⟨by simpa only [id_comp] using h _ (Left.identity Q), h B hB⟩

end Flandrin.OpposingShell
