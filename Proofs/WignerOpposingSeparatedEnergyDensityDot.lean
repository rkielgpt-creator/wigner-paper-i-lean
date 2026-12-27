module
public import WignerOpposingSeparatedOriginalBandDot
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Sequences

@[expose] public section

/-! Genuine density at the two positive-energy endpoints. The
oscillatory test functions from the Fourier calculation are dense;
the square-root multipliers never require differentiation at zero. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Set Real MeasureTheory Filter SchwartzMap
open scoped SchwartzMap Topology ContDiff

def separatedEnergyIntervalDot (W : ℝ) : Set ℝ := Ioo 0 (W^2)

def separatedEnergyCutoffDot (W : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  smoothTransition (((n:ℝ)+1)*x-1)*
    smoothTransition (((n:ℝ)+1)*(W^2-x)-1)

theorem separatedEnergyCutoff_smooth_dot (W : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (separatedEnergyCutoffDot W n) := by
  unfold separatedEnergyCutoffDot
  exact (smoothTransition.contDiff.comp (by fun_prop)).mul
    (smoothTransition.contDiff.comp (by fun_prop))

theorem separatedEnergyCutoff_bounds_dot (W : ℝ) (n : ℕ) (x : ℝ) :
    0≤separatedEnergyCutoffDot W n x ∧ separatedEnergyCutoffDot W n x≤1 := by
  unfold separatedEnergyCutoffDot
  constructor
  · exact mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  · calc
      _ ≤ smoothTransition (((n:ℝ)+1)*x-1)*1 :=
        mul_le_mul_of_nonneg_left (smoothTransition.le_one _) (smoothTransition.nonneg _)
      _ ≤ 1 := by simpa only [mul_one] using smoothTransition.le_one (((n:ℝ)+1)*x-1)

theorem separatedEnergyCutoff_tsupport_dot (W : ℝ) (n : ℕ) :
    tsupport (separatedEnergyCutoffDot W n)⊆
      Icc (1/((n:ℝ)+1)) (W^2-1/((n:ℝ)+1)) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hn : 0<(n:ℝ)+1 := by positivity
  constructor
  · by_contra h
    have hx' : (n+1:ℝ)*x≤1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hn).mp (lt_of_not_ge h).le
    have h0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx')
    exact hx (by simp [separatedEnergyCutoffDot,h0])
  · by_contra h
    have hx' : (n+1:ℝ)*(W^2-x)≤1 := by
      rw [mul_comm]
      apply (le_div_iff₀ hn).mp
      linarith [lt_of_not_ge h]
    have h0 := smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx')
    exact hx (by simp [separatedEnergyCutoffDot,h0])

theorem separatedEnergyCutoff_eventually_one_dot (W : ℝ) (x : ℝ)
    (hx : x∈separatedEnergyIntervalDot W) :
    ∀ᶠ n : ℕ in atTop,separatedEnergyCutoffDot W n x=1 := by
  have hx0 : 0<x := hx.1
  have hx1 : 0<W^2-x := sub_pos.mpr hx.2
  obtain ⟨N,hN⟩ := exists_nat_ge (max (2/x) (2/(W^2-x)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N:ℝ)≤n := by exact_mod_cast hn
  have ha : 2/x≤(n:ℝ)+1 := (le_max_left _ _).trans (hN.trans (by linarith))
  have hb : 2/(W^2-x)≤(n:ℝ)+1 := (le_max_right _ _).trans (hN.trans (by linarith))
  have h1 : 1≤((n:ℝ)+1)*x-1 := by
    have := (div_le_iff₀ hx0).mp ha
    linarith
  have h2 : 1≤((n:ℝ)+1)*(W^2-x)-1 := by
    have := (div_le_iff₀ hx1).mp hb
    linarith
  simp [separatedEnergyCutoffDot,smoothTransition.one_of_one_le h1,smoothTransition.one_of_one_le h2]

def separatedCutoffFunctionDot (W : ℝ) (n : ℕ) (f : 𝓢(ℝ,ℂ)) (x : ℝ) : ℂ :=
  (separatedEnergyCutoffDot W n x:ℂ)*f x

theorem separatedCutoffFunction_tsupport_dot (W : ℝ) (n : ℕ) (f : 𝓢(ℝ,ℂ)) :
    tsupport (separatedCutoffFunctionDot W n f)⊆
      Icc (1/((n:ℝ)+1)) (W^2-1/((n:ℝ)+1)) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  apply separatedEnergyCutoff_tsupport_dot W n
  apply subset_tsupport
  intro h
  exact hx (by simp [separatedCutoffFunctionDot,h])

theorem separatedCutoffFunction_compact_dot (W : ℝ) (n : ℕ) (f : 𝓢(ℝ,ℂ)) :
    HasCompactSupport (separatedCutoffFunctionDot W n f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport (separatedCutoffFunctionDot W n f))
    (separatedCutoffFunction_tsupport_dot W n f)

theorem separatedCutoffFunction_smooth_dot (W : ℝ) (n : ℕ) (f : 𝓢(ℝ,ℂ)) :
    ContDiff ℝ ∞ (separatedCutoffFunctionDot W n f) :=
  (Complex.ofRealCLM.contDiff.comp (separatedEnergyCutoff_smooth_dot W n)).mul f.smooth'

def separatedCutoffSchwartzDot (W : ℝ) (n : ℕ) (f : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  (separatedCutoffFunction_compact_dot W n f).toSchwartzMap (separatedCutoffFunction_smooth_dot W n f)

theorem separatedCutoffSchwartz_support_dot (W : ℝ) (n : ℕ) (f : 𝓢(ℝ,ℂ)) :
    HasCompactSupport (separatedCutoffSchwartzDot W n f:ℝ→ℂ) ∧
    tsupport (separatedCutoffSchwartzDot W n f:ℝ→ℂ)⊆separatedEnergyIntervalDot W := by
  refine ⟨separatedCutoffFunction_compact_dot W n f,?_⟩
  intro x hx
  have hh := separatedCutoffFunction_tsupport_dot W n f hx
  have hn : 0<1/((n:ℝ)+1) := by positivity
  exact ⟨hn.trans_le hh.1,by linarith [hh.2]⟩

/-- The exact L² norm identity is valid for every finite restriction,
not only for unrestricted Lebesgue measure. -/
theorem separatedEnergy_norm_toLp_dot {μ : Measure ℝ} {f : ℝ→ℂ} (hf : MemLp f 2 μ) :
    Real.sqrt (∫ x,‖f x‖^2 ∂μ)=‖hf.toLp f‖ := by
  symm
  rw [Lp.norm_toLp,hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [Real.sqrt_eq_rpow,Real.rpow_two,one_div]

/-- Strong convergence of the actual positive-interior test cutoffs
to the interval localization, in the original full energy L² space. -/
theorem separatedCutoffSchwartz_tendsto_dot (W : ℝ) (f : 𝓢(ℝ,ℂ)) :
    let S := separatedEnergyIntervalDot W
    let hf := (f.memLp 2 two_ne_zero volume).indicator (s:=S) (show MeasurableSet S from measurableSet_Ioo).nullMeasurableSet
    Tendsto (fun n => (separatedCutoffSchwartzDot W n f).toLp 2 volume) atTop
      (𝓝 (hf.toLp (S.indicator (f:ℝ→ℂ)))) := by
  let S := separatedEnergyIntervalDot W
  let F := S.indicator (f:ℝ→ℂ)
  have hF : MemLp F 2 volume := (f.memLp 2 two_ne_zero volume).indicator (s:=S) (show MeasurableSet S from measurableSet_Ioo).nullMeasurableSet
  let g : ℕ→𝓢(ℝ,ℂ) := fun n => separatedCutoffSchwartzDot W n f
  have hg (n : ℕ) : MemLp (g n:ℝ→ℂ) 2 volume := (g n).memLp 2 two_ne_zero volume
  let Q (n : ℕ) (x : ℝ) := ‖g n x-F x‖^2
  have hQm (n : ℕ) : AEStronglyMeasurable (Q n) volume :=
    ((hg n).aestronglyMeasurable.sub hF.aestronglyMeasurable).norm.pow _
  have hD : Integrable (fun x=>‖f x‖^2) := (f.memLp 2 two_ne_zero volume).integrable_norm_pow two_ne_zero
  have hPt (n : ℕ) (x : ℝ) : ‖g n x-F x‖≤‖f x‖ := by
    by_cases hx : x∈S
    · rw [show F x=f x from Set.indicator_of_mem hx _]
      change ‖(separatedEnergyCutoffDot W n x:ℂ)*f x-f x‖≤_
      rw [show (separatedEnergyCutoffDot W n x:ℂ)*f x-f x =
          (((separatedEnergyCutoffDot W n x-1:ℝ):ℂ))*f x by push_cast; ring,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos]
      · obtain ⟨h0,h1⟩ := separatedEnergyCutoff_bounds_dot W n x
        have h2 : -(separatedEnergyCutoffDot W n x-1)≤1 := by linarith
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 (norm_nonneg (f x))
      · exact sub_nonpos.mpr (separatedEnergyCutoff_bounds_dot W n x).2
    · have h0 : g n x=0 := by
        by_contra h
        exact hx ((separatedCutoffSchwartz_support_dot W n f).2 (subset_tsupport _ h))
      rw [h0,show F x=0 from Set.indicator_of_notMem hx _,sub_zero,norm_zero]
      positivity
  have hQb (n : ℕ) : ∀ᵐ x ∂volume, ‖Q n x‖≤‖f x‖^2 := by
    filter_upwards with x
    change |‖g n x-F x‖^2|≤_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hPt n x) _
  have hQl : ∀ᵐ x ∂volume, Tendsto (fun n=>Q n x) atTop (𝓝 (0:ℝ)) := by
    filter_upwards with x
    by_cases hx : x∈S
    · apply tendsto_const_nhds.congr'
      filter_upwards [separatedEnergyCutoff_eventually_one_dot W x hx] with n hn
      simp [Q,g,separatedCutoffSchwartzDot,separatedCutoffFunctionDot,hn,F,Set.indicator_of_mem hx]
    · apply tendsto_const_nhds.congr'
      filter_upwards with n
      have h0 : g n x=0 := by
        by_contra h
        exact hx ((separatedCutoffSchwartz_support_dot W n f).2 (subset_tsupport _ h))
      simp [Q,h0,F,Set.indicator_of_notMem hx]
  have hInt := tendsto_integral_of_dominated_convergence (fun x=>‖f x‖^2) hQm hD hQb hQl
  have hInt' : Tendsto (fun n => ∫ x,Q n x) atTop (𝓝 (0:ℝ)) := by simpa using hInt
  have hSqrt := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hInt'
  change Tendsto (fun n => (g n).toLp 2 volume) atTop (𝓝 (hF.toLp F))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hEq (n : ℕ) : ‖(g n).toLp 2 volume-hF.toLp F‖=Real.sqrt (∫ x,Q n x) := by
    rw [SchwartzMap.toLp_of_ne_zero (g n) two_ne_zero,←(hg n).toLp_sub hF,
      ←separatedEnergy_norm_toLp_dot ((hg n).sub hF)]
    rfl
  simpa only [g,hEq,Function.comp_def,Real.sqrt_zero] using hSqrt

#print axioms separatedEnergyCutoff_smooth_dot
#print axioms separatedEnergyCutoff_bounds_dot
#print axioms separatedEnergyCutoff_tsupport_dot
#print axioms separatedEnergyCutoff_eventually_one_dot
#print axioms separatedCutoffFunction_tsupport_dot
#print axioms separatedCutoffFunction_compact_dot
#print axioms separatedCutoffFunction_smooth_dot
#print axioms separatedCutoffSchwartz_support_dot
#print axioms separatedEnergy_norm_toLp_dot
#print axioms separatedCutoffSchwartz_tendsto_dot

end Wigner.Opposing.Tube
