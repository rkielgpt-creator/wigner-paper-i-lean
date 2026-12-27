module
public import WalkPlancherel
public import WalkHermite
public import WalkJacobian

@[expose] public section

/-!
# Wigner matrix elements and their exact orthogonality constant

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team for the compact mask
consequence of setup.tex 13-18 at d453a6b7. We apply Plancherel on
Schwartz matrix elements before passing to the Hermite columns.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Real MeasureTheory
open scoped ComplexConjugate SchwartzMap

private lemma product_integrable (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x => f x * conj (g x)) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (g.toLp 2 (volume : Measure ℝ)) (f.toLp 2)).congr ?_
  filter_upwards [f.coeFn_toLp (p:=2) (by norm_num), g.coeFn_toLp (p:=2) (by norm_num)]
    with x hf hg
  rw [hf, hg, RCLike.inner_apply]

theorem moyal_schwartz {h : ℝ} (hh : 0 < h) (f g u v : 𝓢(ℝ, ℂ)) :
    (∫ z : ℂ, wigner h f g z.re z.im * conj (wigner h u v z.re z.im)) =
      (((2 * π * h)⁻¹ : ℝ) : ℂ) *
        inner ℂ (u.toLp 2 (volume : Measure ℝ)) (f.toLp 2) *
        inner ℂ (g.toLp 2 (volume : Measure ℝ)) (v.toLp 2) := by
  have mp := MeasurePreserving.symm _ Complex.volume_preserving_equiv_real_prod
  have hi := (mp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr
    (moyal_integrable hh f g u v)
  rw [← mp.integral_comp']
  refine (integral_prod _ hi).trans ?_
  change (∫ q : ℝ, ∫ p : ℝ, wigner h f g q p * conj (wigner h u v q p)) = _
  have he (q y : ℝ) : correlation f g q y * conj (correlation u v q y) =
      (f (q+y) * conj (u (q+y))) * (v (q-y) * conj (g (q-y))) := by
    rw [correlation, correlation, map_mul, starRingEnd_self_apply]
    ring
  simp_rw [moyal_slice hh, he]
  rw [integral_const_mul, correlation_integral
    (F := fun x => f x * conj (u x)) (G := fun x => v x * conj (g x))
    (f.continuous.mul (Complex.continuous_conj.comp u.continuous))
    (v.continuous.mul (Complex.continuous_conj.comp g.continuous))
    (product_integrable f u) (product_integrable v g), schwartz_inner, schwartz_inner]
  push_cast
  ring

def matrixWave {h : ℝ} (hh : 0 < h) (i : ℕ × ℕ) (z : ℂ) : ℂ :=
  wignerLp h (hermiteLp hh i.1) (hermiteLp hh i.2) z

theorem matrixWave_memLp {h : ℝ} (hh : 0 < h) (i : ℕ × ℕ) :
    MemLp (matrixWave hh i) 2 volume := by
  obtain ⟨f, hf⟩ := hermite_schwartz hh i.1
  obtain ⟨g, hg⟩ := hermite_schwartz hh i.2
  unfold matrixWave
  simp only [← hf, ← hg, wignerLp_schwartz]
  refine (memLp_two_iff_integrable_sq_norm (wigner_plane_integrable hh f g).aestronglyMeasurable).mpr ?_
  simpa only [norm_mul, RCLike.norm_conj, sq] using (moyal_integrable hh f g f g).norm

def matrixLp {h : ℝ} (hh : 0 < h) (i : ℕ × ℕ) : Lp ℂ 2 (volume : Measure ℂ) :=
  (matrixWave_memLp hh i).toLp _

theorem matrix_inner {h : ℝ} (hh : 0 < h) (i j : ℕ × ℕ) :
    inner ℂ (matrixLp hh i) (matrixLp hh j) =
      if i = j then (((2 * π * h)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [L2.inner_def]
  have he : (∫ z, inner ℂ (matrixLp hh i z) (matrixLp hh j z)) =
      ∫ z, matrixWave hh j z * conj (matrixWave hh i z) := by
    apply integral_congr_ae
    filter_upwards [(matrixWave_memLp hh i).coeFn_toLp,
      (matrixWave_memLp hh j).coeFn_toLp] with z hi hj
    rw [matrixLp, matrixLp, hi, hj, RCLike.inner_apply]
  rw [he]
  obtain ⟨f, hf⟩ := hermite_schwartz hh j.1
  obtain ⟨g, hg⟩ := hermite_schwartz hh j.2
  obtain ⟨u, hu⟩ := hermite_schwartz hh i.1
  obtain ⟨v, hv⟩ := hermite_schwartz hh i.2
  simp only [matrixWave, ← hf, ← hg, ← hu, ← hv, wignerLp_schwartz]
  rw [moyal_schwartz hh, hf, hg, hu, hv, orthonormal_iff_ite.mp (hermiteLp_orthonormal hh),
    orthonormal_iff_ite.mp (hermiteLp_orthonormal hh)]
  by_cases h₁ : i.1 = j.1
  · by_cases h₂ : j.2 = i.2
    · simp [Prod.ext h₁ h₂.symm]
    · simp [h₂, show i ≠ j from fun e => h₂ (congrArg Prod.snd e.symm)]
  · simp [h₁, show i ≠ j from fun e => h₁ (congrArg Prod.fst e)]

#print axioms moyal_schwartz
#print axioms matrix_inner
end Wigner.Walk
