module
public import OpposingCompRawBand
public import OpposingLowScale

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {β δ z W U t a b : ℝ} {s : Params}

/-- A uniform interval for the input slope of the diagonal phase,
including a collar of the normalized time interval. -/
theorem slope_window (hb : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ disk δ, ∀ z ∈ times,
      -timeC β p z ∈ Ioo (1/(4*β)) (5/β) := by
  let D := {p : BandPoint | p ∈ normalizedDomain β ∧
    -lowC β p ∈ Ioo (1/(4*β)) (5/β)}
  have ho : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hn := (normalizedDomain_open β).mem_nhds hp.1
    have hc := ((lowC_smooth hb).continuousOn.continuousAt hn).neg
    filter_upwards [hn,hc (isOpen_Ioo.mem_nhds hp.2)] with x hx hx'
    exact ⟨hx,hx'⟩
  have hh : ∀ z ∈ times, ((0:Plane),z) ∈ D := by
    intro z hz
    have hz' := times_pos hz
    refine ⟨normalizedDomain_base hb hz',?_⟩
    change -lowC β ((0,0),z) ∈ _
    rw [(low_base_values hb hz').2,← neg_div,neg_neg]
    constructor
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hz.2]
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hz.1]
  obtain ⟨r,hr,hd⟩ := tube ho hh
  exact ⟨r,hr,fun p hp z hz => (hd (show (p,z) ∈ _ from ⟨hp,hz⟩)).2⟩

def slope (β : ℝ) (s : Params) (z U W : ℝ) : ℝ :=
  -s.gammaZ β z + (s.detune/s.rho) * (U / (2*√(U*W))) * Real.cos s.theta

theorem phase_input_deriv (hr : 0 < s.rho) (hu : 0 < U) (hw : 0 < W) :
    HasDerivAt (fun w => s.lambda * s.phase β z w U + s.M*t*w)
      (s.M * (slope β s z U W + t)) W := by
  have hs := ((hasDerivAt_id' W).const_mul U).sqrt (mul_pos hu hw).ne'
  have h := (((((hasDerivAt_id' W).const_mul (s.gammaZ β z*s.rho^2)).const_sub
    (z - s.alphaZ β z*U)).add
    ((hs.const_mul (s.detune*s.rho)).mul_const (Real.cos s.theta))).const_mul
      s.lambda).add ((hasDerivAt_id' W).const_mul (s.M*t))
  convert h using 1
  · rfl
  unfold slope Params.M
  field_simp

/-- The angular term cannot reverse the input velocity on a separated
annulus if the detuning is sufficiently small relative to the radius. -/
theorem slope_bounds {d : ℝ} (hb : 0 < β) (ha : 0 < a) (hd : 0 < d)
    (hU : 0 < U) (hU' : U ≤ d) (hW : a ≤ W) (hr : 0 < s.rho)
    (hγ : -s.gammaZ β z ∈ Ioo (1/(4*β)) (5/β))
    (hs : |s.detune| ≤ (√a / (4*β*√d)) * s.rho) :
    slope β s z U W ∈ Icc (1/(8*β)) (6/β) := by
  have hw := ha.trans_le hW
  have hf : U / (2*√(U*W)) ≤ √d / (2*√a) := by
    rw [Real.sqrt_mul hU.le]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = √U*(2*(√U*√a)) := by nlinarith [congrArg (fun x => 2*√a*x) (sq_sqrt hU.le)]
      _ ≤ _ := by gcongr
  have hθ : |(s.detune/s.rho) * (U / (2*√(U*W))) * Real.cos s.theta| ≤ 1/(8*β) := by
    rw [abs_mul,abs_mul,abs_div,abs_of_pos hr,abs_of_pos (by positivity : 0 < U / (2*√(U*W)))]
    have hη := (div_le_iff₀ hr).mpr hs
    calc
      _ ≤ (√a/(4*β*√d)) * (√d/(2*√a)) * 1 :=
        mul_le_mul (mul_le_mul hη hf (by positivity) (by positivity)) (abs_cos_le_one _)
          (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; norm_num
  have hv := abs_le.mp hθ
  unfold slope
  constructor
  · linarith [hγ.1,hv.1,show 1/(4*β) = 2*(1/(8*β)) by field_simp; norm_num]
  · linarith [hγ.2,hv.2,show 5/β+1/(8*β) ≤ 6/β by field_simp; norm_num]

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
