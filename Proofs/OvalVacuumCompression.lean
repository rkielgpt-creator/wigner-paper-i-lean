module
public import OvalExcessConverse

@[expose] public section

/-! The physical (0,k) compression for a compact mask at Planck scale one.
The shifted complement is only semidefinite. No strict positivity is needed. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior
open scoped ComplexConjugate

variable {K : Set ℂ} {E : ℝ}

/-- The exact area bound for a Hermite matrix entry, from integrated Mehler. -/
theorem cross_mask_bound (hk : IsCompact K) (n m : ℕ) :
    ‖∫ z in K, cross 1 z n m‖ ≤ √(volume.real K / (2*π)) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  have he := cross_L2 (h := 1) zero_lt_one n m
  rw [mul_one] at he
  have hi : Integrable (fun z : ℂ => ‖cross 1 z n m‖^2) :=
    Integrable.of_integral_ne_zero (by rw [he]; positivity)
  have hm := (memLp_two_iff_integrable_sq_norm
    (cross_continuous 1 n m).aestronglyMeasurable).mpr hi
  have hb := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict K)
    Real.HolderConjugate.two_two
    (f := fun _ : ℂ => (1 : ℂ)) (g := fun z => cross 1 z n m)
    (memLp_const _) (by simpa only [ENNReal.ofReal_ofNat] using hm.restrict (s := K))
  simp only [norm_one,one_mul,one_pow,Real.rpow_two,← Real.sqrt_eq_rpow,
    setIntegral_const,smul_eq_mul,mul_one] at hb
  refine (norm_integral_le_integral_norm _).trans (hb.trans ?_)
  rw [← Real.sqrt_mul (by positivity), div_eq_mul_one_div (volume.real K), ← he]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (Eventually.of_forall (fun _ => sq_nonneg _))) measureReal_nonneg)

/-- Cauchy-Schwarz for the shifted physical complement on orthogonal unit waves. -/
theorem localization_orthogonal_compression (hk : IsCompact K)
    (hE : localizationExcess (h := 1) zero_lt_one hk ≤ E)
    {f g : WaveSpace} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : inner ℂ g f = 0) :
    ‖∫ z in K, wignerLp 1 f g z‖^2 ≤
      (1 + E - (∫ z in K, wignerLp 1 f f z).re) *
      (1 + E - (∫ z in K, wignerLp 1 g g z).re) := by
  let A := localization (h := 1) zero_lt_one hk
  let Q := fun x y : WaveSpace => (↑(1+E) : ℂ) * inner ℂ x y - inner ℂ x (A y)
  have hs (x y : WaveSpace) : conj (Q y x) = Q x y := by
    unfold Q
    rw [map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm, inner_conj_symm]
    exact congrArg (_ - ·) ((localization_selfAdjoint zero_lt_one hk).isSymmetric x y)
  have hd (x : WaveSpace) : (Q x x).re =
      (1+E) * ‖x‖^2 - (∫ z in K, wignerLp 1 x x z).re := by
    unfold Q A
    rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,localization_inner]
    rw [show (inner ℂ x x).re = ‖x‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm]
  let q : PreInnerProductSpace.Core ℂ WaveSpace := {
    inner := Q
    conj_inner_symm := hs
    re_inner_nonneg := by
      intro x
      change 0 ≤ (Q x x).re
      rw [hd]
      exact sub_nonneg.mpr (((localizationExcess_le_iff zero_lt_one hk).mp hE).2 x)
    add_left := by
      intro x y z
      simp only [Q,inner_add_left]
      ring
    smul_left := by
      intro x y c
      simp only [Q,inner_smul_left]
      ring }
  have hb : ‖Q f g‖ * ‖Q g f‖ ≤ (Q f f).re * (Q g g).re :=
    @InnerProductSpace.Core.inner_mul_inner_self_le ℂ WaveSpace _ _ _ q f g
  rw [← hs f g,RCLike.norm_conj,← sq,hd,hd,hf,hg,one_pow,mul_one] at hb
  have he : Q g f = -(∫ z in K, wignerLp 1 f g z) := by
    unfold Q A
    rw [hfg,mul_zero,zero_sub,localization_inner]
  rwa [he,norm_neg] at hb

/-- The quantitative vacuum-Hermite compression, with the physical mask and
the complex positive-frequency convention. -/
theorem vacuum_compression (hk : IsCompact K)
    (hE : localizationExcess (h := 1) zero_lt_one hk ≤ E) {k : ℕ} (hk0 : k ≠ 0) :
    ‖∫ z in K, cross 1 z 0 k‖^2 ≤
      (1 + E - (∫ z in K, cross 1 z 0 0).re) *
      (1 + E + √(volume.real K / (2*π))) := by
  have ho := hermiteLp_orthonormal (h := 1) zero_lt_one
  have hb := localization_orthogonal_compression hk hE
    (ho.norm_eq_one 0) (ho.norm_eq_one k) (ho.inner_eq_zero hk0)
  have h0 := ((localizationExcess_le_iff zero_lt_one hk).mp hE).2 (hermiteLp zero_lt_one 0)
  simp_rw [wignerLp_basis zero_lt_one] at hb h0
  rw [ho.norm_eq_one,one_pow,mul_one] at h0
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h0))
  have he := (Complex.abs_re_le_norm _).trans (cross_mask_bound hk k k)
  linarith only [(abs_le.mp he).1]

#print axioms cross_mask_bound
#print axioms localization_orthogonal_compression
#print axioms vacuum_compression
end Wigner.Oval
