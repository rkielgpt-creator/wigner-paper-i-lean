module
public import WignerSupplementGeneralRectangularFirstJetCostsDot
public import WignerPaperISteinStreetCompactTopologicalParameterFiberSublevelDot

@[expose] public section

/-! Thin receiver of the actual compact parameter-fiber analytic
sublevel theorem for the literal rectangular Gram. It changes only
the positive threshold exponent by monotonicity, as required by
the safe-reciprocal moving-TV estimate. The original compact fiber
controls finiteness before applying ENNReal.toReal_mono. No new
sublevel theorem, rank assertion, or analytic realization is assumed
beyond the stated actual family hypotheses of the existing theorem. -/
noncomputable section
namespace WignerPaperISteinStreet
open MeasureTheory Set Metric
open Wigner.SupplementPV.AnalyticWordControlDot
open scoped ENNReal ContDiff Matrix

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {n k : ℕ}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Every actual fiber sublevel of a compact set has finite
measure, since it is contained in the compact second projection.
This is needed for a correct comparison of real-valued masses. -/
theorem generalRectParameterFiberSublevel_finite_dot (f : P→E→ℝ)
    (K : Set (P×E)) (hK : IsCompact K) (p : P) (e : ℝ) :
    volume (parameterFiberSublevelDot f K p e) ≠ ⊤ := by
  have hsubset : parameterFiberSublevelDot f K p e ⊆ Prod.snd '' K := by
    intro x hx
    exact ⟨(p,x),hx.1,rfl⟩
  exact ne_top_of_le_ne_top (hK.image continuous_snd).measure_ne_top (measure_mono hsubset)

/-- True actual Gram derivative finite type, on its compact
parameter fiber, gives exactly the bad-mass threshold needed
by the rectangular TV receiver. Choose the same positive D
as the analytic theorem: for 0<λ≤1, λ^(2D)≤λ^D. -/
theorem generalRectangularBad_of_actual_analyticFiber_dot
    (W : P→E→Matrix (Fin n) (Fin k) ℝ)
    (f : P→E→ℝ) (A : Set P) (U S : Set E) (K : Set (P×E))
    (hK : IsCompact K) (hKU : K⊆A ×ˢ U) (hCover : A ×ˢ S⊆K)
    (hU : IsOpen U) (hConn : IsPreconnected U)
    (hf : ∀ p∈A, AnalyticOnNhd ℝ (f p) U)
    (hnonzero : ∀ p∈A, ∃ x∈U,f p x≠0)
    (hcont : ∀ (m : ℕ) (v : E) z,z∈K →
      ContinuousAt (fun z : P×E=>analyticLineDerivativeDot m (f z.1) z.2 v) z)
    (hReal : ∀ p∈A, ∀ x∈S,f p x=generalRectangularDetDot (W p) x) :
    ∃ D : ℕ, 0<D ∧ ∃ scale₀ C : ℝ,0<scale₀ ∧ scale₀≤1 ∧ 0≤C ∧
      ∀ p∈A, ∀ «λ» : ℝ, 0<«λ» → «λ»≤scale₀ →
        (volume (S ∩ {x | |generalRectangularDetDot (W p) x|≤«λ»^(2*D)})).toReal≤C*«λ» := by
  obtain ⟨D,hD,scale₁,C,hScale₁,hC,hSub⟩ :=
    compact_analytic_topological_parameter_fiber_sublevel_dot f A U K hK hKU hU hConn hf hnonzero hcont
  refine ⟨D,hD,min scale₁ 1,C,lt_min hScale₁ zero_lt_one,min_le_right _ _,hC,?_⟩
  intro p hp «λ» hScale hsmall
  have hScale1 : «λ»≤1 := hsmall.trans (min_le_right _ _)
  have hScale₁' : «λ»≤scale₁ := hsmall.trans (min_le_left _ _)
  have hpow : «λ»^(2*D)≤«λ»^D :=
    pow_le_pow_of_le_one hScale.le hScale1 (by omega)
  have hsubset : S ∩ {x | |generalRectangularDetDot (W p) x|≤«λ»^(2*D)} ⊆
      parameterFiberSublevelDot f K p («λ»^D) := by
    intro x hx
    refine ⟨hCover ⟨hp,hx.1⟩,?_⟩
    rw [hReal p hp x hx.1]
    exact hx.2.trans hpow
  have hfin := generalRectParameterFiberSublevel_finite_dot f K hK p («λ»^D)
  exact (ENNReal.toReal_mono hfin (measure_mono hsubset)).trans
    (hSub p hp «λ» hScale hScale₁')

#print axioms generalRectParameterFiberSublevel_finite_dot
#print axioms generalRectangularBad_of_actual_analyticFiber_dot

end WignerPaperISteinStreet
