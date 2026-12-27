module
public import CoherentSegmentColumn

@[expose] public section

/-! The global quadratic form in bp:globalerror on actual waves and projection segments. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Metric Wigner.Fock Wigner.Strip.Interior

variable {h ρ : ℝ} {S K : Set ℂ}

theorem closed_oval_collar_compact (hk : IsCompact K) (hne : K.Nonempty) (ρ : ℝ) :
    IsCompact {z | infDist z K ≤ ρ} := by
  refine IsCompact.of_isClosed_subset (hk.cthickening (r := ρ))
    (isClosed_le (continuous_infDist_pt K) continuous_const) ?_
  intro z hz
  obtain ⟨y,hy,he⟩ := hk.exists_infDist_eq_dist hne z
  exact mem_cthickening_of_dist_le z y ρ K hy (he.symm.le.trans hz)

theorem coherentMeasure_compact_lt_top (h : ℝ) (hS : IsCompact S) :
    coherentMeasure h S < ⊤ := by
  rw [coherentMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.measure_lt_top

/-- Square root of coherent volume costs half the exponential rate. -/
theorem coherent_volume_absorb (hh : 0 < h) (hρ : 0 < ρ) (S : Set ℂ) :
    exp (-(ρ^2/(256*h))) * √((coherentMeasure h).real S) ≤
      √(volume.real S * 256 / (2*π*ρ^2)) * exp (-(ρ^2/(512*h))) := by
  let A := volume.real S * 256 / (2*π*ρ^2)
  let t := ρ^2/(256*h)
  have ht : 0 ≤ t := by unfold t; positivity
  have hv : 0 ≤ volume.real S := measureReal_nonneg
  have ha : 0 ≤ A := by unfold A; positivity
  have hs : (coherentMeasure h).real S = A*t := by
    unfold A t
    rw [Measure.real, coherentMeasure, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real]
    field_simp
  have hrt : √(A*t) ≤ √A * exp (t/2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt ha, sq, ← Real.exp_add, add_halves]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp t]) ha
  rw [hs]
  refine (mul_le_mul_of_nonneg_left hrt (exp_pos _).le).trans_eq ?_
  change exp (-t) * (√A * exp (t/2)) = √A * _
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  unfold t
  ring

/-- Uniform global estimate on a compact collar from an explicit column rate. -/
theorem ovalCorrection_globalerror_exp {j : ℝ × ℝ → ℝ} {M A C : ℝ}
    (hh : 0 < h) (hj : Measurable j) (hb : ∀ p, |j p| ≤ M)
    (hρ : 0 < ρ) (hS : IsCompact S) (hA : 0 ≤ A)
    (hop : ‖ovalError hh hj hb‖ ≤ C*h)
    (hcol : ∀ z ∈ S, ‖ovalError hh hj hb (coherentState hh z)‖ ≤ A*exp (-(ρ^2/(256*h))))
    (f : WaveSpace) :
    (∫ z, (meanRidge j z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
      C*h * (∫ z in Sᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
      2*A * √(volume.real S * 256 / (2*π*ρ^2)) * exp (-(ρ^2/(512*h))) * ‖f‖^2
      ≤ (inner ℂ f (ovalCorrection hh hj hb f)).re := by
  refine le_trans ?_ (ovalCorrection_globalerror hh hj hb hS.measurableSet
    (coherentMeasure_compact_lt_top h hS) (by positivity) hop hcol f)
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_assoc A, ← mul_assoc 2 A, mul_assoc (2*A) (√(_ / _))]
  exact mul_le_mul_of_nonneg_left (coherent_volume_absorb hh hρ S) (by positivity)

variable {R δ ε : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ : ℝ → ℝ}
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hρ : 0 < ρ) (hδ : 3*ρ ≤ δ)
    (charts : SegmentJointCharts K (3*ρ) l u G)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hone : ∀ v ∈ Icc (0:ℝ) (2*ρ), χ v = 1)
    (hcut : ∀ v, 3*ρ ≤ v → χ v = 0) (hs : ContDiff ℝ 2 χ)

include hk hconv hint hc hp hper hρ hδ charts hχ hone hcut hs in
/-- The physical averaged correction loses only O(h) times the exterior
coherent mass, plus a uniform exponential remainder. The proof derives
the operator norm and the column bound from the stated geometric inputs. -/
theorem ovalGamma_segment_globalerror :
    let j := ovalFamilyGamma K l u G χ
    let hj := ovalGamma_segment_measurable hk hint charts hcut hs.continuous.measurable
    let hb := ovalGamma_segment_bound hc hp hδ hχ hcut
    let S := {z | infDist z K ≤ ρ}
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ ρ^2 / 64 → ∀ f : WaveSpace,
      (∫ z, (meanRidge j z).re * ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
        C*h * (∫ z in Sᶜ, ‖coherentV hh f z‖^2 ∂coherentMeasure h) -
        D * exp (-(ρ^2/(512*h))) * ‖f‖^2 ≤ (inner ℂ f (ovalCorrection hh hj hb f)).re := by
  intro j hj hb S
  have hS : IsCompact S := closed_oval_collar_compact hk (hint.mono interior_subset) _
  obtain ⟨C,hC,hop⟩ := ovalGamma_segment_error_norm hc hp hρ hδ hχ hone hcut hs hj
  let M := segmentInteriorBound R δ ε
  let A := 2*M + M*√2
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb (0,0))
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨C,2*A*√(volume.real S * 256 / (2*π*ρ^2)),hC,by positivity,?_⟩
  intro h hh hsmall f
  apply ovalCorrection_globalerror_exp hh hj hb hρ hS hA (hop h hh) _ f
  intro z hz
  exact ovalGamma_segment_column hh hk hconv hint hc hp hper hρ hδ charts hχ hone hcut
    hs.continuous.measurable hsmall hz

#print axioms coherent_volume_absorb
#print axioms ovalCorrection_globalerror_exp
#print axioms ovalGamma_segment_globalerror
end Wigner.Oval
