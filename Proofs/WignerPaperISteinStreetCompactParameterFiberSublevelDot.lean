module

public import WignerPaperISteinStreetAnalyticBallExtensionDot
public import WignerPaperISteinStreetCompactAnalyticFiniteTypeDot
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

@[expose] public section

noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot

variable {P E : Type*} [PseudoMetricSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

/-- Actual sublevel of a parameter fiber, using the original function and
the original compact set, not an ambient substitute. -/
def parameterFiberSublevelDot (f : P → E → ℝ) (K : Set (P × E))
    (p : P) (ε : ℝ) : Set E :=
  {x | (p,x) ∈ K ∧ |f p x| ≤ ε}

/-- From an actual compact uniform ball finite-type witness, derive one
uniform sublevel bound O(lam) on every parameter fiber, with threshold
lam^(N+1). The proof uses finitely many original centers, actual local
smooth extensions on their collars, and the already native Haar ambient
sublevel theorem. It does not assume an analytic extension to all of E. -/
theorem compact_parameter_fiber_sublevel_of_finite_type_dot
    (f : P → E → ℝ) (A : Set P) (U : Set E) (K : Set (P × E))
    (hK : IsCompact K) (hKU : K ⊆ A ×ˢ U) (hU : IsOpen U)
    (hf : ∀ p ∈ A, AnalyticOnNhd ℝ (f p) U)
    (N : ℕ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hFT : ∀ z ∈ K, ∃ n : ℕ, ∃ v : E, n ≤ N ∧ (n = 0 ∨ ‖v‖ = 1) ∧
      ∀ y : P × E, dist y z < ρ →
        c < |analyticLineDerivativeDot n (f y.1) y.2 v|) :
    ∃ lam0 C : ℝ, 0 < lam0 ∧ 0 ≤ C ∧
      ∀ p ∈ A, ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
        (volume (parameterFiberSublevelDot f K p (lam^(N+1)))).toReal ≤ C * lam := by
  classical
  have hlocal : ∀ z : K, ∃ r : ℝ, 0 < r ∧ 3*r < ρ ∧
      Metric.closedBall z.val.2 (5*r) ⊆ U := by
    intro z
    have hxU : z.val.2 ∈ U := (hKU z.property).2
    obtain ⟨t,ht,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
    let r := min ρ t / 6
    have hr : 0 < r := div_pos (lt_min hρ ht) (by norm_num)
    have h3 : 3*r < ρ := by
      dsimp [r]
      linarith only [hρ,min_le_left ρ t]
    have h5 : 5*r < t := by
      dsimp [r]
      linarith only [ht,min_le_right ρ t]
    refine ⟨r,hr,h3,?_⟩
    intro y hy
    apply hball
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) h5)
  choose r hr h3r h5r using hlocal
  let balls : K → Set (P × E) := fun z => Metric.ball z.val (r z)
  have hcover : K ⊆ ⋃ z, balls z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (hr ⟨z,hz⟩)⟩
  obtain ⟨T,hT⟩ := hK.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) hcover
  let a : ℝ := 2+2/c
  have ha : 0 < a := by dsimp [a]; positivity
  let C0 : K → ℝ := fun z =>
    (volume (Metric.closedBall (0 : E) (2*r z))).toReal *
      ((2^N : ℕ) : ℝ) * (2*a) / (2*r z)
  have hC0 : ∀ z, 0 ≤ C0 z := by
    intro z
    have hz := hr z
    dsimp [C0]
    positivity
  let C : ℝ := ∑ z ∈ T, C0 z
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => hC0 z
  refine ⟨min 1 (c/2),C,lt_min one_pos (by positivity),hC,?_⟩
  intro p hp lam hlam hlam0
  have hlam1 : lam ≤ 1 := le_trans hlam0 (min_le_left _ _)
  have hlamc : lam ≤ c/2 := le_trans hlam0 (min_le_right _ _)
  let Δ : ℝ := a*lam
  have hΔ : 0 < Δ := mul_pos ha hlam
  let cell : K → Set E := fun z =>
    if dist p z.val.1 < r z then
      Metric.closedBall z.val.2 (r z) ∩ {x | |f p x| ≤ lam^(N+1)}
    else ∅
  have hcellFin : ∀ z, volume (cell z) ≠ ⊤ := by
    intro z
    have hs : cell z ⊆ Metric.closedBall z.val.2 (r z) := by
      by_cases hz : dist p z.val.1 < r z
      · simp only [cell,ite_eq_left hz]
        exact Set.inter_subset_left
      · simp [cell,hz]
    exact ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_ne_top (measure_mono hs)
  have hcell : ∀ z : K, (volume (cell z)).toReal ≤ C0 z * lam := by
    intro z
    by_cases hact : dist p z.val.1 < r z
    · have hrz := hr z
      obtain ⟨g,hg,hfg⟩ := analytic_ball_actual_smooth_extension_dot (f p) (hf p hp)
        (by positivity : 0 < 4*r z) (by linarith : 4*r z < 5*r z) (h5r z)
      have hcellEq : cell z =
          Metric.closedBall z.val.2 (r z) ∩ {x | |g x| ≤ lam^(N+1)} := by
        ext x
        by_cases hx : x ∈ Metric.closedBall z.val.2 (r z)
        · have hx4 : x ∈ Metric.closedBall z.val.2 (4*r z) :=
            Metric.closedBall_subset_closedBall (by linarith) hx
          simp [cell,hact,hx,hfg hx4]
        · simp [cell,hact,hx]
      have hcellMeas : MeasurableSet (cell z) := by
        rw [hcellEq]
        exact measurableSet_closedBall.inter (isClosed_le hg.continuous.abs continuous_const).measurableSet
      let g0 : E → ℝ := fun x => g (x + z.val.2)
      have hg0 : ContDiff ℝ ∞ g0 :=
        hg.comp (contDiff_id.add contDiff_const)
      have hshift : (fun x : E => x + z.val.2) ⁻¹' cell z =
          WignerPaperISteinStreet.ambientSublevelDot g0 (r z) (lam^(N+1)) := by
        rw [hcellEq,WignerPaperISteinStreet.ambientSublevelDot]
        ext x
        simp [g0,Metric.mem_closedBall,dist_eq_norm]
      have hshiftM : Measurable (fun x : E => x + z.val.2) :=
        measurable_id.add measurable_const
      have hmeasure :
          volume (WignerPaperISteinStreet.ambientSublevelDot g0 (r z) (lam^(N+1))) =
            volume (cell z) := by
        rw [←hshift,←Measure.map_apply hshiftM hcellMeas,map_add_right_eq_self volume z.val.2]
      obtain ⟨n,v,hn,hunit,hbound⟩ := hFT z.val z.property
      let v0 : E := if n = 0 then 0 else v
      have hv0 : ‖v0‖ ≤ 1 := by
        by_cases hn0 : n = 0
        · simp [v0,hn0]
        · simp [v0,hn0,hunit.resolve_left hn0]
      have hEqOpen : EqOn (f p) g (Metric.ball z.val.2 (4*r z)) :=
        hfg.mono Metric.ball_subset_closedBall
      have hder : ∀ x : E, ‖x‖ ≤ 3*r z →
          c ≤ |iteratedFDeriv ℝ n g0 x (fun _ : Fin n => v0)| := by
        intro x hx
        have hdist : dist (x + z.val.2) z.val.2 = ‖x‖ := by simp [dist_eq_norm]
        have hnear : dist (p,x + z.val.2) z.val < ρ := by
          rw [Prod.dist_eq]
          change max (dist p z.val.1) (dist (x + z.val.2) z.val.2) < ρ
          rw [hdist]
          exact max_lt (lt_trans hact (by linarith only [hrz,h3r z]))
            (lt_of_le_of_lt hx (h3r z))
        have hxOpen : x + z.val.2 ∈ Metric.ball z.val.2 (4*r z) := by
          rw [Metric.mem_ball,hdist]
          linarith
        have hlineEq := actual_line_derivative_eq_of_eqOn_open_dot Metric.isOpen_ball
          hEqOpen hxOpen n v0
        have hdirEq :
            analyticLineDerivativeDot n (f p) (x + z.val.2) v0 =
            analyticLineDerivativeDot n (f p) (x + z.val.2) v := by
          by_cases hn0 : n = 0
          · simp [analyticLineDerivativeDot,v0,hn0]
          · simp [v0,hn0]
        have hsmallDer : c < |analyticLineDerivativeDot n (f p) (x + z.val.2) v0| := by
          rw [hdirEq]
          exact hbound (p,x + z.val.2) hnear
        change c ≤ |iteratedFDeriv ℝ n (fun x : E => g (x + z.val.2)) x
          (fun _ : Fin n => v0)|
        rw [iteratedFDeriv_comp_add_right n z.val.2 x,
          ←smooth_line_derivative_eq_diagonal_dot g hg n (x + z.val.2) v0,←hlineEq]
        exact le_of_lt hsmallDer
      have hpow : (2/Δ)^n*lam^(N+1)<c :=
        finite_type_general_power_choice_dot hc hlam hlam1 hlamc hn
      have hloc := WignerPaperISteinStreet.ambient_finiteType_sublevel_dot g0 hg0
        (r := r z) (Δ := Δ) (A := lam^(N+1)) (c := c)
        hrz hΔ (pow_nonneg hlam.le _) v0 hv0 n hder hpow
      have hNpow : ((2^n : ℕ) : ℝ) ≤ ((2^N : ℕ) : ℝ) := by
        simpa only [Nat.cast_pow,Nat.cast_two] using
          (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn)
      calc
        (volume (cell z)).toReal =
            (volume (WignerPaperISteinStreet.ambientSublevelDot g0 (r z) (lam^(N+1)))).toReal :=
          congrArg ENNReal.toReal hmeasure.symm
        _ ≤ (volume (Metric.closedBall (0:E) (2*r z))).toReal *
            (((2^n:ℕ):ℝ)*(2*Δ))/(2*r z) := hloc
        _ ≤ (volume (Metric.closedBall (0:E) (2*r z))).toReal *
            (((2^N:ℕ):ℝ)*(2*Δ))/(2*r z) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hNpow (by positivity : 0 ≤ 2*Δ))
              ENNReal.toReal_nonneg) (by positivity)
        _ = C0 z * lam := by dsimp [C0,Δ]; ring
    · simpa [cell,hact] using mul_nonneg (hC0 z) hlam.le
  have hbadCover : parameterFiberSublevelDot f K p (lam^(N+1)) ⊆ ⋃ z ∈ T, cell z := by
    intro x hx
    change (p,x) ∈ K ∧ |f p x| ≤ lam^(N+1) at hx
    obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (hT hx.1)
    have hmax : max (dist p z.val.1) (dist x z.val.2) < r z := by
      simpa only [balls,Metric.mem_ball,Prod.dist_eq] using hxz
    have hact : dist p z.val.1 < r z := lt_of_le_of_lt (le_max_left _ _) hmax
    have hxBall : x ∈ Metric.closedBall z.val.2 (r z) :=
      Metric.mem_closedBall.mpr (le_trans (le_max_right _ _) hmax.le)
    refine Set.mem_iUnion₂.mpr ⟨z,hz,?_⟩
    simp only [cell,ite_eq_left hact]
    exact ⟨hxBall,hx.2⟩
  have hmeasureLe : volume (parameterFiberSublevelDot f K p (lam^(N+1))) ≤
      ∑ z ∈ T, volume (cell z) :=
    (measure_mono hbadCover).trans (measure_biUnion_finset_le T cell)
  have hSumFin : (∑ z ∈ T, volume (cell z)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun z _ => hcellFin z)
  have hreal := ENNReal.toReal_mono hSumFin hmeasureLe
  rw [ENNReal.toReal_sum (fun z _ => hcellFin z)] at hreal
  calc
    (volume (parameterFiberSublevelDot f K p (lam^(N+1)))).toReal ≤
        ∑ z ∈ T, C0 z * lam := hreal.trans (Finset.sum_le_sum fun z _ => hcell z)
    _ = C * lam := by simp [C,Finset.sum_mul]

/-- A complete generic analytic compact-fiber finite-type sublevel receiver.
All derivative orders, thresholds, collar radii and finite cell choices
are obtained before the variable parameter and the small-set threshold.
The only nonidentity input is the actual analytic function's nonzero
value somewhere for each parameter; no uniform determinant lower bound
or globally smooth scalar extension is assumed. -/
theorem compact_analytic_parameter_fiber_sublevel_dot
    (f : P → E → ℝ) (A : Set P) (U : Set E) (K : Set (P × E))
    (hK : IsCompact K) (hKU : K ⊆ A ×ˢ U) (hU : IsOpen U)
    (hConn : IsPreconnected U)
    (hf : ∀ p ∈ A, AnalyticOnNhd ℝ (f p) U)
    (hnonzero : ∀ p ∈ A, ∃ x ∈ U, f p x ≠ 0)
    (hcont : ∀ (n : ℕ) (v : E) z, z ∈ K →
      ContinuousAt (fun z : P × E => analyticLineDerivativeDot n (f z.1) z.2 v) z) :
    ∃ D : ℕ, 0 < D ∧ ∃ lam0 C : ℝ, 0 < lam0 ∧ 0 ≤ C ∧
      ∀ p ∈ A, ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
        (volume (parameterFiberSublevelDot f K p (lam^D))).toReal ≤ C * lam := by
  obtain ⟨N,c,ρ,hc,hρ,hFT⟩ :=
    compact_analytic_uniform_finite_type_ball_dot f A U K hK hKU hConn hf hnonzero hcont
  obtain ⟨lam0,C,hlam0,hC,hbound⟩ :=
    compact_parameter_fiber_sublevel_of_finite_type_dot f A U K hK hKU hU hf N hc hρ hFT
  exact ⟨N+1,Nat.succ_pos N,lam0,C,hlam0,hC,hbound⟩

#print axioms compact_parameter_fiber_sublevel_of_finite_type_dot
#print axioms compact_analytic_parameter_fiber_sublevel_dot

end Wigner.SupplementPV.AnalyticWordControlDot
