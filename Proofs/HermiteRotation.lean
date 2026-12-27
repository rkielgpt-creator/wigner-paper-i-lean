module
public import HermiteBasis

@[expose] public section

/-! The physical oscillator rotation on the full complex L² space. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

abbrev WaveSpace := Lp ℂ 2 (volume : Measure ℝ)

/-- Rotation on the coefficient circle, omitting the common half-angle. -/
def phaseWave {h : ℝ} (hh : 0 < h) (f : WaveSpace) (z : ℂ) : WaveSpace :=
  ∑' i : ℕ, (conj z ^ i * inner ℂ (hermiteLp hh i) f) • hermiteLp hh i

theorem phaseWave_sum {h : ℝ} (hh : 0 < h) (f : WaveSpace) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun i : ℕ => (conj z ^ i * inner ℂ (hermiteLp hh i) f) • hermiteLp hh i)
      (phaseWave hh f z) := by
  have hs := (hermiteLp_orthonormal hh).orthogonalFamily.summable_iff_norm_sq_summable
    (fun i => conj z ^ i * inner ℂ (hermiteLp hh i) f)
  simp only [LinearIsometry.toSpanSingleton_apply, norm_mul, norm_pow, RCLike.norm_conj,
    hz, one_pow, one_mul] at hs
  exact (hs.mpr (hermite_parseval hh f).summable).hasSum

theorem phaseWave_inner {h : ℝ} (hh : 0 < h) (f : WaveSpace) {z : ℂ} (hz : ‖z‖ = 1)
    (n : ℕ) :
    inner ℂ (hermiteLp hh n) (phaseWave hh f z) =
      conj z ^ n * inner ℂ (hermiteLp hh n) f := by
  have hs := (phaseWave_sum hh f hz).mapL (innerSL ℂ (hermiteLp hh n))
  simp only [innerSL_apply_apply, inner_smul_right,
    orthonormal_iff_ite.mp (hermiteLp_orthonormal hh)] at hs
  apply hs.unique
  apply (hasSum_ite_eq n _).congr_fun
  intro i
  by_cases hi : n = i
  · subst i
    simp
  · simp [hi, Ne.symm hi]

theorem phaseWave_partial_bound {h : ℝ} (hh : 0 < h) (f : WaveSpace) {z : ℂ} (hz : ‖z‖ = 1)
    (s : Finset ℕ) :
    ‖∑ i ∈ s, (conj z ^ i * inner ℂ (hermiteLp hh i) f) • hermiteLp hh i‖ ≤ ‖f‖ := by
  have he := (hermiteLp_orthonormal hh).orthogonalFamily.norm_sum
    (fun i => conj z^i * inner ℂ (hermiteLp hh i) f) s
  simp only [LinearIsometry.toSpanSingleton_apply, norm_mul, norm_pow, RCLike.norm_conj,
    hz, one_pow, one_mul] at he
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (he.le.trans ((hermiteLp_orthonormal hh).sum_inner_products_le f))

theorem phaseWave_norm {h : ℝ} (hh : 0 < h) (f : WaveSpace) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖phaseWave hh f z‖ = ‖f‖ := by
  have hs := hermite_parseval hh (phaseWave hh f z)
  simp only [phaseWave_inner hh f hz, norm_mul, norm_pow, RCLike.norm_conj, hz, one_pow,
    one_mul] at hs
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hs.unique (hermite_parseval hh f))

def oscillatorPhase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((-((n:ℝ)+1/2)*t : ℝ):ℂ) * Complex.I)

theorem oscillatorPhase_unit (t : ℝ) (n : ℕ) : ‖oscillatorPhase t n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem oscillatorPhase_factor (t : ℝ) (n : ℕ) :
    oscillatorPhase t n = oscillatorPhase t 0 * conj (circleMap 0 1 t)^n := by
  simp only [oscillatorPhase, circleMap_zero, Complex.ofReal_one, one_mul,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

def rotated {h : ℝ} (hh : 0 < h) (t : ℝ) (f : WaveSpace) : WaveSpace :=
  oscillatorPhase t 0 • phaseWave hh f (circleMap 0 1 t)

theorem rotated_inner {h : ℝ} (hh : 0 < h) (t : ℝ) (f : WaveSpace) (n : ℕ) :
    inner ℂ (hermiteLp hh n) (rotated hh t f) =
      oscillatorPhase t n * inner ℂ (hermiteLp hh n) f := by
  rw [rotated, inner_smul_right, phaseWave_inner hh f (by simp), oscillatorPhase_factor t n,
    mul_assoc]

theorem rotated_norm {h : ℝ} (hh : 0 < h) (t : ℝ) (f : WaveSpace) :
    ‖rotated hh t f‖ = ‖f‖ := by
  rw [rotated, norm_smul, oscillatorPhase_unit, one_mul, phaseWave_norm hh f (by simp)]

theorem hermite_ext {h : ℝ} (hh : 0 < h) {f g : WaveSpace}
    (H : ∀ n, inner ℂ (hermiteLp hh n) f = inner ℂ (hermiteLp hh n) g) : f = g := by
  apply sub_eq_zero.mp
  apply hermite_complete hh
  intro n
  rw [inner_sub_right, H, sub_self]

theorem rotated_zero {h : ℝ} (hh : 0 < h) (f : WaveSpace) : rotated hh 0 f = f := by
  apply hermite_ext hh
  intro n
  simp [rotated_inner, oscillatorPhase]

theorem rotated_add {h : ℝ} (hh : 0 < h) (s t : ℝ) (f : WaveSpace) :
    rotated hh (s+t) f = rotated hh s (rotated hh t f) := by
  apply hermite_ext hh
  intro n
  rw [rotated_inner, rotated_inner, rotated_inner, ← mul_assoc]
  unfold oscillatorPhase
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The phase convention includes the half-integer zero-point shift. -/
def oscillatorRotation {h : ℝ} (hh : 0 < h) (t : ℝ) : WaveSpace ≃ₗᵢ[ℂ] WaveSpace where
  toFun := rotated hh t
  invFun := rotated hh (-t)
  left_inv f := by rw [← rotated_add, neg_add_cancel, rotated_zero]
  right_inv f := by rw [← rotated_add, add_neg_cancel, rotated_zero]
  map_add' f g := by
    apply hermite_ext hh
    intro n
    simp only [rotated_inner, inner_add_right, mul_add]
  map_smul' a f := by
    apply hermite_ext hh
    intro n
    simp only [rotated_inner, inner_smul_right, RingHom.id_apply, mul_left_comm]
  norm_map' := rotated_norm hh t

theorem rotation_basis {h : ℝ} (hh : 0 < h) (t : ℝ) (n : ℕ) :
    oscillatorRotation hh t (hermiteLp hh n) = oscillatorPhase t n • hermiteLp hh n := by
  apply hermite_ext hh
  intro i
  change inner ℂ (hermiteLp hh i) (rotated hh t _) = _
  rw [rotated_inner, inner_smul_right, orthonormal_iff_ite.mp (hermiteLp_orthonormal hh)]
  by_cases hn : i = n
  · rw [hn]
  · simp [hn]

#print axioms phaseWave_sum
#print axioms rotated_add
#print axioms oscillatorRotation
#print axioms rotation_basis
end Wigner.Fock
