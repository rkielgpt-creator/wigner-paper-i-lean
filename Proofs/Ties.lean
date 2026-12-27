module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Set MeasureTheory Filter
noncomputable section
/-- Under arbitrary atomless sigma-finite product measures on the real line,
all finitely many coordinates are almost surely distinct. -/
theorem pi_ae_injective {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ x ∂Measure.pi μ, Function.Injective x := by
  cases n with
  | zero =>
    filter_upwards with x
    exact fun i => Fin.elim0 i
  | succ n =>
    have h (i j : Fin (n+1)) : ∀ᵐ x ∂Measure.pi μ, i≠j → x i ≠ x j := by
      by_cases hij : i=j
      · simp [hij]
      · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
        let ν := Measure.pi (fun j => μ (i.succAbove j))
        have hh : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(μ i).prod ν, p.1 ≠ p.2 k := by
          apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)).compl)).mpr
          filter_upwards with t
          exact (Measure.ae_eval_ne (fun j => μ (i.succAbove j)) k t).mono fun x hx => Ne.symm hx
        have hm := measurePreserving_piFinSuccAbove μ i
        have H := hm.quasiMeasurePreserving.ae hh
        filter_upwards [H] with x hx
        exact fun _ => hx
    have H : ∀ᵐ x ∂Measure.pi μ, ∀ i j, i≠j → x i ≠ x j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h i j
    filter_upwards [H] with x hx
    exact fun i j h => by_contra (fun h' => hx i j h' h)
#print axioms pi_ae_injective
end
end Flandrin
