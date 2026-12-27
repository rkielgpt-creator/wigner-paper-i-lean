module
public import Mode
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Supplement (5.4) finite coefficient-to-Hilbert--Schmidt step:
integrate the actual torus Bessel estimate against the positive
radial-squared Gaussian weights. Author's exact Gamma moment is
used, so every normalized monomial has integrated squared size one.
No completeness of an infinite polynomial series or a formal
Hilbert--Schmidt identity is assumed. -/
open Complex MeasureTheory Finset Set
open scoped BigOperators ENNReal

noncomputable section
namespace Wigner.SupplementPV
open Flandrin

def coherentRadialMonomialDot {d:ℕ} (k:Fin d→ℕ) (u:Fin d→ℝ) : ℝ :=
  ∏ i,u i^(k i)/(Nat.factorial (k i):ℝ)

def coherentRadialMassDot {d:ℕ} (u:Fin d→ℝ) : ℝ :=
  Real.exp (-∑ i,u i)

def coherentPairRadialMassDot {d:ℕ} (p:(Fin d→ℝ)×(Fin d→ℝ)) : ℝ :=
  coherentRadialMassDot p.1*coherentRadialMassDot p.2

abbrev CoherentModePairDot (d:ℕ) := (Fin d→ℕ)×(Fin d→ℕ)

def coherentPairMonomialDot {d:ℕ} (k:CoherentModePairDot d)
    (p:(Fin d→ℝ)×(Fin d→ℝ)) : ℝ :=
  coherentRadialMonomialDot k.1 p.1*coherentRadialMonomialDot k.2 p.2

def coherentRadialPairMeasureDot (d:ℕ) :
    Measure ((Fin d→ℝ)×(Fin d→ℝ)) := (radiiAxis d).prod (radiiAxis d)

theorem gamma_normalized_integrable_dot (k:ℕ) :
    Integrable (fun u:ℝ => Real.exp (-u)*(u^k/(Nat.factorial k:ℝ))) posAxis := by
  have h : Integrable (fun u:ℝ => u^k*Real.exp (-(1*u))) posAxis := by
    apply Integrable.of_integral_ne_zero
    rw [posAxis,gamma_moment k 1 zero_lt_one]
    positivity
  have hk : (Nat.factorial k:ℝ)≠0 := by positivity
  convert h.const_mul (Nat.factorial k:ℝ)⁻¹ using 1
  funext u
  simp only [one_mul]
  ring

theorem gamma_normalized_integral_dot (k:ℕ) :
    ∫u:ℝ,Real.exp (-u)*(u^k/(Nat.factorial k:ℝ)) ∂posAxis=1 := by
  have he : (fun u:ℝ => Real.exp (-u)*(u^k/(Nat.factorial k:ℝ))) =
      fun u=>(Nat.factorial k:ℝ)⁻¹*(u^k*Real.exp (-(1*u))) := by
    funext u
    simp only [one_mul]
    ring
  rw [he,integral_const_mul,posAxis,gamma_moment k 1 zero_lt_one]
  simp [show (Nat.factorial k:ℝ)≠0 by positivity]

theorem coherentRadialMass_product_dot {d:ℕ} (u:Fin d→ℝ) :
    coherentRadialMassDot u=∏ i,Real.exp (-(u i)) := by
  unfold coherentRadialMassDot
  rw [←Real.exp_sum,Finset.sum_neg_distrib]

theorem coherentMonomialMass_product_dot {d:ℕ} (k:Fin d→ℕ) (u:Fin d→ℝ) :
    coherentRadialMassDot u*coherentRadialMonomialDot k u=
      ∏ i,Real.exp (-(u i))*(u i^(k i)/(Nat.factorial (k i):ℝ)) := by
  rw [coherentRadialMass_product_dot,coherentRadialMonomialDot,Finset.prod_mul_distrib]

theorem coherentMonomialMass_integrable_dot {d:ℕ} (k:Fin d→ℕ) :
    Integrable (fun u => coherentRadialMassDot u*coherentRadialMonomialDot k u)
      (radiiAxis d) := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  simp_rw [coherentMonomialMass_product_dot]
  exact Integrable.fintype_prod (fun i => gamma_normalized_integrable_dot (k i))

theorem coherentMonomialMass_integral_dot {d:ℕ} (k:Fin d→ℕ) :
    ∫u,coherentRadialMassDot u*coherentRadialMonomialDot k u ∂radiiAxis d=1 := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  simp_rw [coherentMonomialMass_product_dot]
  unfold radiiAxis
  rw [integral_fintype_prod_eq_prod (μ:=fun _ :Fin d=>posAxis)
    (fun (i:Fin d) (u:ℝ)=>Real.exp (-u)*(u^(k i)/(Nat.factorial (k i):ℝ)))]
  simp [gamma_normalized_integral_dot]

theorem coherentPairMonomialMass_integrable_dot {d:ℕ} (k:CoherentModePairDot d) :
    Integrable (fun p => coherentPairRadialMassDot p*coherentPairMonomialDot k p)
      (coherentRadialPairMeasureDot d) := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  have h := (coherentMonomialMass_integrable_dot k.1).mul_prod
      (coherentMonomialMass_integrable_dot k.2)
  unfold coherentRadialPairMeasureDot
  convert h using 1
  funext p
  simp [coherentPairRadialMassDot,coherentPairMonomialDot]
  ring

theorem coherentPairMonomialMass_integral_dot {d:ℕ} (k:CoherentModePairDot d) :
    ∫p,coherentPairRadialMassDot p*coherentPairMonomialDot k p
      ∂coherentRadialPairMeasureDot d=1 := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  let : SigmaFinite (radiiAxis d) := by unfold radiiAxis; infer_instance
  have he : (fun p => coherentPairRadialMassDot p*coherentPairMonomialDot k p)=
      fun p => (coherentRadialMassDot p.1*coherentRadialMonomialDot k.1 p.1)*
        (coherentRadialMassDot p.2*coherentRadialMonomialDot k.2 p.2) := by
    funext p
    unfold coherentPairRadialMassDot coherentPairMonomialDot
    ring
  rw [he,coherentRadialPairMeasureDot,integral_prod_mul
    (fun u:Fin d→ℝ=>coherentRadialMassDot u*coherentRadialMonomialDot k.1 u)
    (fun u:Fin d→ℝ=>coherentRadialMassDot u*coherentRadialMonomialDot k.2 u)]
  simp only [coherentMonomialMass_integral_dot,mul_one]

theorem positiveRadii_ae_dot (d:ℕ) : ∀ᵐ u ∂radiiAxis d, ∀ i,0<u i := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  rw [radiiAxis]
  apply Filter.eventually_all.2
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _:Fin d=>posAxis) (i:=i)).eventually
    (ae_restrict_mem measurableSet_Ioi)

theorem positivePairRadii_ae_dot (d:ℕ) :
    ∀ᵐ p ∂coherentRadialPairMeasureDot d,(∀ i,0<p.1 i)∧∀ i,0<p.2 i := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  let : SigmaFinite (radiiAxis d) := by unfold radiiAxis; infer_instance
  have hm : MeasurableSet {p:(Fin d→ℝ)×(Fin d→ℝ) | (∀ i,0<p.1 i)∧∀ i,0<p.2 i} := by
    change MeasurableSet ({p:(Fin d→ℝ)×(Fin d→ℝ)|∀ i,0<p.1 i} ∩
      {p:(Fin d→ℝ)×(Fin d→ℝ)|∀ i,0<p.2 i})
    apply MeasurableSet.inter
    · rw [show {p:(Fin d→ℝ)×(Fin d→ℝ)|∀ i,0<p.1 i} =
        ⋂ i,{p |0<p.1 i} by ext p; simp]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
        ((measurable_pi_apply i).comp measurable_fst)
    · rw [show {p:(Fin d→ℝ)×(Fin d→ℝ)|∀ i,0<p.2 i} =
        ⋂ i,{p |0<p.2 i} by ext p; simp]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
        ((measurable_pi_apply i).comp measurable_snd)
  rw [coherentRadialPairMeasureDot,Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [positiveRadii_ae_dot d] with u hu
  filter_upwards [positiveRadii_ae_dot d] with v hv
  exact ⟨hu,hv⟩

theorem coherentRadialExp_integrable_dot (d:ℕ) {c:ℝ} (hc:0<c) :
    Integrable (fun u:Fin d→ℝ=>Real.exp (-c*∑ i,u i)) (radiiAxis d) := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  have h1 : Integrable (fun u:ℝ=>Real.exp (-(c*u))) posAxis := by
    apply Integrable.of_integral_ne_zero
    simpa [posAxis] using (show (∫u:ℝ in Ioi 0, u^0*Real.exp (-(c*u)))≠0 by
      rw [gamma_moment 0 c hc]; positivity)
  have he (u:Fin d→ℝ) : Real.exp (-c*∑ i,u i)=∏ i,Real.exp (-(c*u i)) := by
    rw [←Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  exact Integrable.fintype_prod fun _=>h1

theorem coherentRadialExp_integral_dot (d:ℕ) {c:ℝ} (hc:0<c) :
    ∫u:Fin d→ℝ,Real.exp (-c*∑ i,u i) ∂radiiAxis d=(1/c)^d := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  have he (u:Fin d→ℝ) : Real.exp (-c*∑ i,u i)=∏ i,Real.exp (-(c*u i)) := by
    rw [←Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  unfold radiiAxis
  rw [integral_fintype_prod_eq_prod (μ:=fun _ :Fin d=>posAxis)
    (fun (_:Fin d) (u:ℝ)=>Real.exp (-(c*u)))]
  have h1 : ∫u:ℝ,Real.exp (-(c*u)) ∂posAxis=1/c := by
    simpa [posAxis] using gamma_moment 0 c hc
  simp [h1]

def coherentRadiiTotalDot {d:ℕ} (p:(Fin d→ℝ)×(Fin d→ℝ)) : ℝ :=
  (∑ i,p.1 i)+(∑ i,p.2 i)

theorem coherentPairEnvelope_mass_dot {d:ℕ} {q:ℝ} (hq:q<1) (C:ℝ) :
    Integrable (fun p=>coherentPairRadialMassDot p*(C^2*Real.exp (q*coherentRadiiTotalDot p)))
      (coherentRadialPairMeasureDot d) ∧
      (∫ p, coherentPairRadialMassDot p*(C^2*Real.exp (q*coherentRadiiTotalDot p))
        ∂coherentRadialPairMeasureDot d) = C^2*(1/(1-q))^(2*d) := by
  let : SigmaFinite posAxis := by unfold posAxis; infer_instance
  let : SigmaFinite (radiiAxis d) := by unfold radiiAxis; infer_instance
  have hc : 0<1-q := by linarith
  have he : (fun p:(Fin d→ℝ)×(Fin d→ℝ) =>
      coherentPairRadialMassDot p*(C^2*Real.exp (q*coherentRadiiTotalDot p))) =
      fun p => C^2*(Real.exp (-(1-q)*∑ i,p.1 i)*Real.exp (-(1-q)*∑ i,p.2 i)) := by
    funext p
    unfold coherentPairRadialMassDot coherentRadialMassDot coherentRadiiTotalDot
    let X:ℝ:=∑ i,p.1 i
    let Y:ℝ:=∑ i,p.2 i
    change (Real.exp (-X)*Real.exp (-Y))*(C^2*Real.exp (q*(X+Y))) =
      C^2*(Real.exp (-(1-q)*X)*Real.exp (-(1-q)*Y))
    calc
      _ = C^2*(Real.exp (-X)*Real.exp (-Y)*Real.exp (q*(X+Y))) := by ring
      _ = C^2*Real.exp (-X + -Y + q*(X+Y)) := by
        rw [←Real.exp_add,←Real.exp_add]
      _ = C^2*Real.exp (-(1-q)*X+-(1-q)*Y) := by congr 2; ring
      _ = _ := by rw [Real.exp_add]
  rw [he]
  constructor
  · exact ((coherentRadialExp_integrable_dot d hc).mul_prod
      (coherentRadialExp_integrable_dot d hc)).const_mul _
  · rw [integral_const_mul,coherentRadialPairMeasureDot,integral_prod_mul
      (fun u:Fin d→ℝ=>Real.exp (-(1-q)*∑ i,u i))
      (fun u:Fin d→ℝ=>Real.exp (-(1-q)*∑ i,u i))]
    simp only [coherentRadialExp_integral_dot d hc]
    rw [show 2*d=d+d by omega,pow_add]

/-- Finite coefficients of weighted coherent kernel: once the torus
Bessel inequality is proved at each radius, this exact moment
calculation yields the finite Hilbert--Schmidt bound. There is no
dependence on the chosen finite set of matrix entries. -/
theorem finiteWeightedHS_from_radialBessel_dot {d:ℕ} {q:ℝ} (hq:q<1) (C:ℝ)
    (A:CoherentModePairDot d→ℂ) (S:Finset (CoherentModePairDot d))
    (hB : ∀ p:(Fin d→ℝ)×(Fin d→ℝ), (∀ i,0<p.1 i) → (∀ i,0<p.2 i) →
      ∑ k∈S,‖A k‖^2*coherentPairMonomialDot k p ≤
        C^2*Real.exp (q*coherentRadiiTotalDot p)) :
    ∑ k∈S,‖A k‖^2 ≤ C^2*(1/(1-q))^(2*d) := by
  classical
  let f := fun p:(Fin d→ℝ)×(Fin d→ℝ) => coherentPairRadialMassDot p*
    ∑ k∈S,‖A k‖^2*coherentPairMonomialDot k p
  let g := fun p:(Fin d→ℝ)×(Fin d→ℝ) => coherentPairRadialMassDot p*
    (C^2*Real.exp (q*coherentRadiiTotalDot p))
  have hfEq : f=fun p=>∑ k∈S,‖A k‖^2*
      (coherentPairRadialMassDot p*coherentPairMonomialDot k p) := by
    funext p
    dsimp [f]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hf : Integrable f (coherentRadialPairMeasureDot d) := by
    rw [hfEq]
    exact integrable_finsetSum _ fun k _ => (coherentPairMonomialMass_integrable_dot k).const_mul _
  have hg := (coherentPairEnvelope_mass_dot hq C (d:=d)).1
  have hgf : f≤ᵐ[coherentRadialPairMeasureDot d] g := by
    filter_upwards [positivePairRadii_ae_dot d] with p hp
    exact mul_le_mul_of_nonneg_left (hB p hp.1 hp.2)
      (by unfold coherentPairRadialMassDot coherentRadialMassDot; positivity)
  have hI := integral_mono_ae hf hg hgf
  have hF : ∫p,f p ∂coherentRadialPairMeasureDot d = ∑ k∈S,‖A k‖^2 := by
    rw [hfEq,integral_finsetSum]
    · simp_rw [integral_const_mul,coherentPairMonomialMass_integral_dot,mul_one]
    · intro k _
      exact (coherentPairMonomialMass_integrable_dot k).const_mul _
  rw [hF] at hI
  exact hI.trans_eq (coherentPairEnvelope_mass_dot hq C (d:=d)).2


#print axioms coherentRadialMonomialDot
#print axioms coherentRadialMassDot
#print axioms coherentPairRadialMassDot
#print axioms CoherentModePairDot
#print axioms coherentPairMonomialDot
#print axioms coherentRadialPairMeasureDot
#print axioms gamma_normalized_integrable_dot
#print axioms gamma_normalized_integral_dot
#print axioms coherentRadialMass_product_dot
#print axioms coherentMonomialMass_product_dot
#print axioms coherentMonomialMass_integrable_dot
#print axioms coherentMonomialMass_integral_dot
#print axioms coherentPairMonomialMass_integrable_dot
#print axioms coherentPairMonomialMass_integral_dot
#print axioms positiveRadii_ae_dot
#print axioms positivePairRadii_ae_dot
#print axioms coherentRadialExp_integrable_dot
#print axioms coherentRadialExp_integral_dot
#print axioms coherentRadiiTotalDot
#print axioms coherentPairEnvelope_mass_dot
#print axioms finiteWeightedHS_from_radialBessel_dot
end Wigner.SupplementPV
