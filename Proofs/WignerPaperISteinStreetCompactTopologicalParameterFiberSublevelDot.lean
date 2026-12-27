module

public import WignerPaperISteinStreetCompactParameterFiberSublevelDot
public import WignerSupplementCompactTopologicalFiberFiniteTypeDot

@[expose] public section

noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology ContDiff ENNReal BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

/-- Local true Haar sublevel cost on a fixed closed ball. Only actual
analyticity on the open collar is used; the smooth extension is a
proof device and agrees with the original function on a larger ball. -/
theorem analytic_fiber_local_closedBall_sublevel_dot
    (f : E → ℝ) (U : Set E) (z : E) (hf : AnalyticOnNhd ℝ f U)
    (N : ℕ) {c ρ r : ℝ} (hc : 0 < c) (hr : 0 < r) (h3r : 3*r < ρ)
    (h5r : Metric.closedBall z (5*r) ⊆ U)
    (hFT : ∃ n : ℕ, ∃ v : E, n ≤ N ∧ (n = 0 ∨ ‖v‖ = 1) ∧
      ∀ y : E, dist y z < ρ → c < |analyticLineDerivativeDot n f y v|)
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hlamc : lam ≤ c/2) :
    (volume (Metric.closedBall z r ∩ {x | |f x| ≤ lam^(N+1)})).toReal ≤
      (volume (Metric.closedBall (0:E) (2*r))).toReal *
        ((2^N : ℕ) : ℝ) * (2*(2+2/c))/(2*r)*lam := by
  let a : ℝ := 2+2/c
  have ha : 0 < a := by dsimp [a]; positivity
  let Δ : ℝ := a*lam
  have hΔ : 0 < Δ := mul_pos ha hlam
  let cell : Set E := Metric.closedBall z r ∩ {x | |f x| ≤ lam^(N+1)}
  obtain ⟨g,hg,hfg⟩ := analytic_ball_actual_smooth_extension_dot f hf
    (by positivity : 0 < 4*r) (by linarith : 4*r < 5*r) h5r
  have hcellEq : cell = Metric.closedBall z r ∩ {x | |g x| ≤ lam^(N+1)} := by
    ext x
    by_cases hx : x ∈ Metric.closedBall z r
    · have hx4 : x ∈ Metric.closedBall z (4*r) :=
        Metric.closedBall_subset_closedBall (by linarith) hx
      simp [cell,hx,hfg hx4]
    · simp [cell,hx]
  have hcellMeas : MeasurableSet cell := by
    rw [hcellEq]
    exact measurableSet_closedBall.inter (isClosed_le hg.continuous.abs continuous_const).measurableSet
  let g0 : E → ℝ := fun x => g (x + z)
  have hg0 : ContDiff ℝ ∞ g0 := hg.comp (contDiff_id.add contDiff_const)
  have hshift : (fun x : E => x + z) ⁻¹' cell =
      WignerPaperISteinStreet.ambientSublevelDot g0 r (lam^(N+1)) := by
    rw [hcellEq,WignerPaperISteinStreet.ambientSublevelDot]
    ext x
    simp [g0,Metric.mem_closedBall,dist_eq_norm]
  have hshiftM : Measurable (fun x : E => x + z) :=
    measurable_id.add measurable_const
  have hmeasure :
      volume (WignerPaperISteinStreet.ambientSublevelDot g0 r (lam^(N+1))) =
        volume cell := by
    rw [←hshift,←Measure.map_apply hshiftM hcellMeas,map_add_right_eq_self volume z]
  obtain ⟨n,v,hn,hunit,hbound⟩ := hFT
  let v0 : E := if n = 0 then 0 else v
  have hv0 : ‖v0‖ ≤ 1 := by
    by_cases hn0 : n = 0
    · simp [v0,hn0]
    · simp [v0,hn0,hunit.resolve_left hn0]
  have hEqOpen : EqOn f g (Metric.ball z (4*r)) :=
    hfg.mono Metric.ball_subset_closedBall
  have hder : ∀ x : E, ‖x‖ ≤ 3*r →
      c ≤ |iteratedFDeriv ℝ n g0 x (fun _ : Fin n => v0)| := by
    intro x hx
    have hdist : dist (x + z) z = ‖x‖ := by simp [dist_eq_norm]
    have hnear : dist (x + z) z < ρ := by
      rw [hdist]
      exact lt_of_le_of_lt hx h3r
    have hxOpen : x + z ∈ Metric.ball z (4*r) := by
      rw [Metric.mem_ball,hdist]
      linarith
    have hlineEq := actual_line_derivative_eq_of_eqOn_open_dot Metric.isOpen_ball
      hEqOpen hxOpen n v0
    have hdirEq :
        analyticLineDerivativeDot n f (x + z) v0 =
        analyticLineDerivativeDot n f (x + z) v := by
      by_cases hn0 : n = 0
      · simp [analyticLineDerivativeDot,v0,hn0]
      · simp [v0,hn0]
    have hsmallDer : c < |analyticLineDerivativeDot n f (x + z) v0| := by
      rw [hdirEq]
      exact hbound (x + z) hnear
    change c ≤ |iteratedFDeriv ℝ n (fun x : E => g (x + z)) x
      (fun _ : Fin n => v0)|
    rw [iteratedFDeriv_comp_add_right n z x,
      ←smooth_line_derivative_eq_diagonal_dot g hg n (x + z) v0,←hlineEq]
    exact le_of_lt hsmallDer
  have hpow : (2/Δ)^n*lam^(N+1)<c :=
    finite_type_general_power_choice_dot hc hlam hlam1 hlamc hn
  have hloc := WignerPaperISteinStreet.ambient_finiteType_sublevel_dot g0 hg0
    (r := r) (Δ := Δ) (A := lam^(N+1)) (c := c)
    hr hΔ (pow_nonneg hlam.le _) v0 hv0 n hder hpow
  have hNpow : ((2^n : ℕ) : ℝ) ≤ ((2^N : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_two] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hn)
  change (volume cell).toReal ≤ _
  calc
    (volume cell).toReal =
        (volume (WignerPaperISteinStreet.ambientSublevelDot g0 r (lam^(N+1)))).toReal :=
      congrArg ENNReal.toReal hmeasure.symm
    _ ≤ (volume (Metric.closedBall (0:E) (2*r))).toReal *
        (((2^n:ℕ):ℝ)*(2*Δ))/(2*r) := hloc
    _ ≤ (volume (Metric.closedBall (0:E) (2*r))).toReal *
        (((2^N:ℕ):ℝ)*(2*Δ))/(2*r) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hNpow (by positivity : 0 ≤ 2*Δ))
          ENNReal.toReal_nonneg) (by positivity)
    _ = _ := by dsimp [Δ,a]; ring

/-- A purely topological parameter version of the compact fiber estimate.
All constants and a finite spatial ball cover are chosen before the
variable parameter. For each active cell of that parameter's fiber,
choose a center *in the original fiber*. The cell has doubled radius,
so the actual finite-type witness there controls the entire shifted
local ball and its collar. No distance or metric on P is used. -/
theorem compact_topological_parameter_fiber_sublevel_of_finite_type_dot
    (f : P → E → ℝ) (A : Set P) (U : Set E) (K : Set (P × E))
    (hK : IsCompact K) (hKU : K ⊆ A ×ˢ U) (hU : IsOpen U)
    (hf : ∀ p ∈ A, AnalyticOnNhd ℝ (f p) U)
    (N : ℕ) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hFT : ∀ z ∈ K, ∃ n : ℕ, ∃ v : E, n ≤ N ∧ (n = 0 ∨ ‖v‖ = 1) ∧
      ∀ y : E, dist y z.2 < ρ →
        c < |analyticLineDerivativeDot n (f z.1) y v|) :
    ∃ lam0 C : ℝ, 0 < lam0 ∧ 0 ≤ C ∧
      ∀ p ∈ A, ∀ lam : ℝ, 0 < lam → lam ≤ lam0 →
        (volume (parameterFiberSublevelDot f K p (lam^(N+1)))).toReal ≤ C * lam := by
  classical
  let Q : Set E := Prod.snd '' K
  have hQ : IsCompact Q := hK.image continuous_snd
  have hQU : Q ⊆ U := by
    rintro z ⟨w,hw,rfl⟩
    exact (hKU hw).2
  have hlocal : ∀ z : Q, ∃ r : ℝ, 0 < r ∧ 6*r < ρ ∧
      ∀ x ∈ Metric.ball z.val r, Metric.closedBall x (10*r) ⊆ U := by
    intro z
    obtain ⟨t,ht,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hQU z.property))
    let r := min ρ t / 12
    have hr : 0 < r := div_pos (lt_min hρ ht) (by norm_num)
    have h6 : 6*r < ρ := by
      dsimp [r]
      linarith only [hρ,min_le_left ρ t]
    have h11 : 11*r < t := by
      dsimp [r]
      linarith only [ht,min_le_right ρ t]
    refine ⟨r,hr,h6,?_⟩
    intro x hx y hy
    apply hball
    apply Metric.mem_ball.mpr
    have htri := dist_triangle y x z.val
    have hx' := Metric.mem_ball.mp hx
    have hy' := Metric.mem_closedBall.mp hy
    linarith only [htri,hx',hy',h11]
  choose r hr h6r h10r using hlocal
  let balls : Q → Set E := fun z => Metric.ball z.val (r z)
  have hcover : Q ⊆ ⋃ z, balls z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (hr ⟨z,hz⟩)⟩
  obtain ⟨T,hT⟩ := hQ.elim_finite_subcover balls (fun _ => Metric.isOpen_ball) hcover
  let C0 : Q → ℝ := fun z =>
    (volume (Metric.closedBall (0:E) (4*r z))).toReal *
      ((2^N : ℕ) : ℝ) * (2*(2+2/c))/(4*r z)
  have hC0 (z : Q) : 0 ≤ C0 z := by
    have hz := hr z
    dsimp [C0]
    positivity
  let C : ℝ := ∑ z ∈ T, C0 z
  have hC : 0 ≤ C := Finset.sum_nonneg fun z _ => hC0 z
  refine ⟨min 1 (c/2),C,lt_min one_pos (by positivity),hC,?_⟩
  intro p hp lam hlam hlam0
  have hlam1 : lam ≤ 1 := le_trans hlam0 (min_le_left _ _)
  have hlamc : lam ≤ c/2 := le_trans hlam0 (min_le_right _ _)
  let active (z : Q) : Prop := ∃ x : E, (p,x) ∈ K ∧ x ∈ balls z
  let center (z : Q) : E := if h : active z then Classical.choose h else z.val
  have hcenter (z : Q) (h : active z) :
      (p,center z) ∈ K ∧ center z ∈ balls z := by
    simp only [center,dite_eq_left h]
    exact Classical.choose_spec h
  let cell : Q → Set E := fun z =>
    if active z then
      Metric.closedBall (center z) (2*r z) ∩ {x | |f p x| ≤ lam^(N+1)}
    else ∅
  have hcellFin : ∀ z, volume (cell z) ≠ ⊤ := by
    intro z
    have hs : cell z ⊆ Metric.closedBall (center z) (2*r z) := by
      by_cases hz : active z
      · simp only [cell,ite_eq_left hz]
        exact Set.inter_subset_left
      · simp [cell,hz]
    exact ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_ne_top (measure_mono hs)
  have hcell (z : Q) : (volume (cell z)).toReal ≤ C0 z * lam := by
    by_cases hact : active z
    · obtain ⟨hzK,hzBall⟩ := hcenter z hact
      have hrz := hr z
      have h3 : 3*(2*r z) < ρ := by linarith only [h6r z]
      have h5 : Metric.closedBall (center z) (5*(2*r z)) ⊆ U := by
        have hrad : 5*(2*r z) = 10*r z := by ring
        rw [hrad]
        exact h10r z (center z) hzBall
      have hFTz : ∃ n : ℕ, ∃ v : E, n ≤ N ∧ (n = 0 ∨ ‖v‖=1) ∧
          ∀ y : E, dist y (center z) < ρ → c < |analyticLineDerivativeDot n (f p) y v| :=
        hFT (p,center z) hzK
      have hloc := analytic_fiber_local_closedBall_sublevel_dot (f p) U (center z) (hf p hp)
        N hc (by positivity : 0 < 2*r z) h3 h5 hFTz hlam hlam1 hlamc
      have hrad : 2*(2*r z) = 4*r z := by ring
      simpa only [cell,ite_eq_left hact,C0,hrad] using hloc
    · simpa [cell,hact] using mul_nonneg (hC0 z) hlam.le
  have hbadCover : parameterFiberSublevelDot f K p (lam^(N+1)) ⊆ ⋃ z ∈ T, cell z := by
    intro x hx
    change (p,x)∈K ∧ |f p x|≤lam^(N+1) at hx
    have hxQ : x ∈ Q := ⟨(p,x),hx.1,rfl⟩
    obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (hT hxQ)
    have hact : active z := ⟨x,hx.1,hxz⟩
    have hzBall := (hcenter z hact).2
    have hxBall : x ∈ Metric.closedBall (center z) (2*r z) := by
      apply Metric.mem_closedBall.mpr
      have hx' : dist x z.val < r z := Metric.mem_ball.mp hxz
      have hc' : dist (center z) z.val < r z := Metric.mem_ball.mp hzBall
      have htri := dist_triangle x z.val (center z)
      rw [dist_comm z.val (center z)] at htri
      linarith only [hx',hc',htri]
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

/-- Full actual analytic compact-fiber sublevel bound, with merely
topological parameters. In particular P may be the compact closure
of countably many coefficient arrays with their product topology.
The ordinary analytic finite-type witness is taken on each original
fiber; no compact-limit Lie group realization is assumed. -/
theorem compact_analytic_topological_parameter_fiber_sublevel_dot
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
    compact_analytic_uniform_finite_type_fiber_ball_dot f A U K hK hKU hConn hf hnonzero hcont
  obtain ⟨lam0,C,hlam0,hC,hbound⟩ :=
    compact_topological_parameter_fiber_sublevel_of_finite_type_dot f A U K hK hKU hU hf N hc hρ hFT
  exact ⟨N+1,Nat.succ_pos N,lam0,C,hlam0,hC,hbound⟩

#print axioms analytic_fiber_local_closedBall_sublevel_dot
#print axioms compact_topological_parameter_fiber_sublevel_of_finite_type_dot
#print axioms compact_analytic_topological_parameter_fiber_sublevel_dot

end Wigner.SupplementPV.AnalyticWordControlDot
