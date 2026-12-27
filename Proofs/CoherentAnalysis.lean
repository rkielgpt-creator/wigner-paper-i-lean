module
public import CoherentRidge

@[expose] public section

/-! The coherent isometry into the physical phase-plane L² space. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

abbrev CoherentSpace (h : ℝ) := Lp ℂ 2 (coherentMeasure h)

variable {h : ℝ} (hh : 0 < h)

theorem coherentV_parseval (f g : WaveSpace) :
    (∫ z, coherentV hh f z * conj (coherentV hh g z) ∂coherentMeasure h) = inner ℂ g f := by
  have hs (x : ℝ) : vacuumSmear h (fun _ => 1) x = 1 := by
    simp only [vacuumSmear, one_mul, integral_complex_ofReal, vacuumDensity_shift_mass hh,
      Complex.ofReal_one]
  have he := coherentV_ridge hh (j := fun _ => 1) (M := 1) measurable_const
    (fun _ => (norm_one : ‖(1:ℂ)‖ = 1).le) 0 f g
  simp only [hs, one_mul] at he
  rw [he, ← (oscillatorRotation hh 0).inner_map_map g f, L2.inner_def]
  simp only [RCLike.inner_apply]

theorem coherentV_isometry (f : WaveSpace) :
    (∫ z, ‖coherentV hh f z‖^2 ∂coherentMeasure h) = ‖f‖^2 := by
  have he := coherentV_parseval hh f f
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal,
    inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [he, Complex.ofReal_pow]
  rfl

def coherentLp (f : WaveSpace) : CoherentSpace h :=
  (coherentV_memLp hh f).toLp _

private theorem coherentLp_ae (f : WaveSpace) :
    ⇑(coherentLp hh f) =ᵐ[coherentMeasure h] coherentV hh f :=
  (coherentV_memLp hh f).coeFn_toLp

private theorem coherentLp_inner (f g : WaveSpace) :
    inner ℂ (coherentLp hh g) (coherentLp hh f) = inner ℂ g f := by
  rw [L2.inner_def, ← coherentV_parseval hh]
  apply integral_congr_ae
  filter_upwards [coherentLp_ae hh f, coherentLp_ae hh g] with z hf hg
  rw [RCLike.inner_apply, hf, hg]

def coherentAnalysis : WaveSpace →ₗᵢ[ℂ] CoherentSpace h where
  toFun := coherentLp hh
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coherentLp_ae hh (f+g), Lp.coeFn_add (coherentLp hh f) (coherentLp hh g),
      coherentLp_ae hh f, coherentLp_ae hh g] with z ha hb hf hg
    rw [ha, hb, Pi.add_apply, hf, hg, coherentV, inner_add_right]
    rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [coherentLp_ae hh (c • f), Lp.coeFn_smul c (coherentLp hh f),
      coherentLp_ae hh f] with z ha hb hf
    rw [ha, RingHom.id_apply, hb, Pi.smul_apply, hf, coherentV, inner_smul_right]
    rfl
  norm_map' f := by
    have he := congrArg (fun w : ℂ => ‖w‖) (coherentLp_inner hh f f)
    simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem coherentAnalysis_ae (f : WaveSpace) :
    ⇑(coherentAnalysis hh f) =ᵐ[coherentMeasure h] coherentV hh f :=
  coherentLp_ae hh f

#print axioms coherentV_parseval
#print axioms coherentV_isometry
#print axioms coherentAnalysis
#print axioms coherentAnalysis_ae
end Wigner.Fock
