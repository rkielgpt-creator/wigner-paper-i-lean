module
public import CarrierPhase
public import OvalFlatGaussianFubini
public import OvalFlatGaussianLimit

@[expose] public section

/-!
# The physical real-carrier limit for entire graphs

OUR-ADAPTATION for Ryan Kielhorn's Wigner project of Account 5's
`OvalFlatGaussianFubini` and `OvalFlatGaussianLimit` (5d109734), using the
centered modulation and normalization of `unbounded.tex` lines 129-143 and
276-305. The earlier real-carrier calculation is credited in the project's
`2026-12-25-wigner-epigraph-infinite-index-rigidity.md` §2.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Filter Set Topology Wigner.Fock Wigner.Oval
open scoped ComplexConjugate

/-- At positive width this is the centered Gaussian with frequency `m / σ^2`
and normalization `(π σ^2)^(-1/4)`. The right-hand limit ignores other widths. -/
def centeredCarrier (σ x m : ℝ) : WaveSpace :=
  if hσ : 0 < σ then
    ((↑((√(√(π * σ^2)))⁻¹) : ℂ)) • flatGaussianWave (σ^2) (pow_pos hσ _) x m
  else 0

/-- The restriction of the half-plane kernel to real arguments. -/
def carrierKernel (F : ℂ → ℂ) (x m n : ℝ) : ℂ :=
  Complex.exp ((↑(m+n) : ℂ) * F (x + (↑((m-n)/2) : ℂ) * Complex.I)) / (↑(m+n) : ℂ)

theorem integrable_centeredCarrier {σ : ℝ} (hσ : 0 < σ) (x m n : ℝ) :
    Integrable (wignerLp 1 (centeredCarrier σ x m) (centeredCarrier σ x n)) := by
  simp only [centeredCarrier, dite_eq_left hσ]
  change Integrable (fun z : ℂ => wignerLp 1 _ _ z)
  simp_rw [wignerLp_smul]
  exact (integrable_flatGaussianWave_wigner hσ x m n).const_mul _

/-- The strict-subgraph identity before normalization. The horizontal shift
takes the entire graph to `z ↦ F(x + z)`. No growth bound is imposed. -/
theorem flatGaussianWave_subgraph_integral_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ x : ℝ, (F x).im = 0) {σ : ℝ} (hσ : 0 < σ) (x l d : ℝ) :
    (∫ z in {z : ℂ | z.im < (F z.re).re},
      wignerLp 1 (flatGaussianWave (σ^2) (pow_pos hσ _) x (l+d))
        (flatGaussianWave (σ^2) (pow_pos hσ _) x (l-d)) z) =
      ((2*(π:ℂ))⁻¹ * (2*(√(π*σ^2):ℂ)) * Complex.exp (-((l:ℂ)^2+(d:ℂ)^2)/(σ:ℂ)^2)) *
        ∫ v : ℝ, flatGaussianPair (fun z => F (x+z)) l d σ v := by
  have hf : Measurable (fun q : ℝ => (F q).re) :=
    (Complex.continuous_re.comp (hF.continuous.comp Complex.continuous_ofReal)).measurable
  rw [integral_subgraph_coordinates (integrable_flatGaussianWave_wigner hσ x (l+d) (l-d)) hf x]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  unfold flatGaussianPair flatJ
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [flatGaussianWave_wigner]
  dsimp only
  have hreal : ((F (↑(x+v) : ℂ)).re : ℂ) = F (↑(x+v) : ℂ) :=
    Complex.ext rfl (hr (x+v)).symm
  rw [flatGaussian_wigner_contour hσ, Complex.ofReal_sub, hreal, Complex.ofReal_add]
  exact mul_assoc _ _ _

private theorem packet_coefficient {σ : ℝ} (hσ : 0 < σ) (l d : ℝ) :
    (rowScale σ (l+d) : ℂ) * (rowScale σ (l-d) : ℂ) *
      ((↑((√(√(π*σ^2)))⁻¹) : ℂ) * (↑((√(√(π*σ^2)))⁻¹) : ℂ) *
        ((2*(π:ℂ))⁻¹ * (2*(√(π*σ^2):ℂ)) * Complex.exp (-((l:ℂ)^2+(d:ℂ)^2)/(σ:ℂ)^2))) =
      (π : ℂ)⁻¹ * (σ : ℂ)⁻¹ := by
  have he : ((l+d)^2+(l-d)^2)/(2*σ^2) = (l^2+d^2)/σ^2 := by ring
  have ha : ((√(√(π*σ^2)))⁻¹) * ((√(√(π*σ^2)))⁻¹) = (√(π*σ^2))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  rw [← Complex.ofReal_mul, rowScale_mul hσ, he, ← Complex.ofReal_mul, ha]
  push_cast
  rw [neg_div, Complex.exp_neg]
  have hs := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hw := Complex.ofReal_ne_zero.mpr (show √(π*σ^2) ≠ 0 by positivity)
  have hz := Complex.exp_ne_zero (((l:ℂ)^2+(d:ℂ)^2)/(σ:ℂ)^2)
  field_simp

/-- The identity in the real-carrier calculation before taking the limit.
The midpoint is `l`, the half-difference is `d`, and `v = q - x`. -/
theorem scaled_centeredCarrier_integral {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ x : ℝ, (F x).im = 0) {σ : ℝ} (hσ : 0 < σ) (x l d : ℝ) :
    (rowScale σ (l+d) : ℂ) * (rowScale σ (l-d) : ℂ) *
      (∫ z in {z : ℂ | z.im < (F z.re).re},
        wignerLp 1 (centeredCarrier σ x (l+d)) (centeredCarrier σ x (l-d)) z) =
    (π : ℂ)⁻¹ * ((σ : ℂ)⁻¹ *
      ∫ v : ℝ, flatGaussianPair (fun z => F (x+z)) l d σ v) := by
  simp only [centeredCarrier, dite_eq_left hσ, wignerLp_smul, Complex.conj_ofReal]
  rw [integral_const_mul, flatGaussianWave_subgraph_integral_entire hF hr hσ x l d,
    ← mul_assoc _ _ (∫ v : ℝ, flatGaussianPair (fun z => F (x+z)) l d σ v),
    ← mul_assoc _ _ (∫ v : ℝ, flatGaussianPair (fun z => F (x+z)) l d σ v),
    packet_coefficient hσ, mul_assoc]

private theorem inv_pi_mul_sqrt :
    (π : ℂ)⁻¹ * (√π : ℂ) = (↑(1 / √π : ℝ) : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  have hp := Real.pi_pos
  have hs := Real.sqrt_pos.mpr hp
  field_simp
  exact Real.sq_sqrt hp.le

/-- Physical entry limit of `unbounded.tex`, lines 282-298. Both packets
have unit Gaussian normalization and their phases are centered at `x`.
This calculation uses no positivity or finite-index hypothesis. -/
theorem tendsto_centeredCarrier {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hr : ∀ x : ℝ, (F x).im = 0) (x : ℝ) {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    Tendsto (fun σ : ℝ => (rowScale σ m : ℂ) * (rowScale σ n : ℂ) *
      (∫ z in {z : ℂ | z.im < (F z.re).re},
        wignerLp 1 (centeredCarrier σ x m) (centeredCarrier σ x n) z))
      (𝓝[>] 0) (𝓝 ((↑(1 / √π : ℝ) : ℂ) * carrierKernel F x m n)) := by
  let l := (m+n)/2
  let d := (m-n)/2
  have hl : 0 < l := half_pos (add_pos hm hn)
  have hG : Differentiable ℂ (fun z : ℂ => F (x+z)) :=
    hF.comp (differentiable_const _ |>.add differentiable_id)
  have hreal (q : ℝ) : (F ((x : ℂ)+q)).im = 0 := by
    rw [← Complex.ofReal_add]
    exact hr (x+q)
  have h := (tendsto_scaled_flatGaussianPair hG hreal hl d).const_mul (π : ℂ)⁻¹
  have hsum : 2 * (l : ℂ) = (↑(m+n) : ℂ) := by
    unfold l
    push_cast
    ring
  rw [← mul_assoc, inv_pi_mul_sqrt, hsum] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have he := scaled_centeredCarrier_integral hF hr (show 0 < σ from hσ) x l d
  rw [show l+d = m by unfold l d; ring, show l-d = n by unfold l d; ring] at he
  exact he.symm

#print axioms integrable_centeredCarrier
#print axioms flatGaussianWave_subgraph_integral_entire
#print axioms scaled_centeredCarrier_integral
#print axioms tendsto_centeredCarrier
end Wigner.NegativeCorrection
