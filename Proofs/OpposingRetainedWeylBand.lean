module
public import OpposingRetainedBox

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set
open scoped ComplexConjugate

/-- The original signed-detuning band with the literal Cartesian
kernel, a normalized radial energy mask, and a separate angular and
radial factor on each side. -/
def retainedWeylBand (e L : ℝ) (j : ℕ) (χTube ζ χz χg : ℝ → ℝ) (E : ℝ × ℝ → ℝ)
    (R q η l u : ℝ) (h g : TubeAngularL2) (v f : ℝ → ℂ) : ℂ :=
  ∫ τ in Icc (q*l) (q*u), ∫ t in Ioi (0:ℝ),
    ((retainedOriginalMask e L χTube ζ χz χg (fun _ => 1) R q η τ t (0,0):ℂ) *
      tubeWeight e (1/R) τ t R j) *
      (∫ x, ∫ y, retainedWeylEntry (shearB e) (frequency (1/R) τ) t
        (fun p => (E (p.1/(R*q^2),p.2/(R*q^2)):ℂ)) h g v f (x,y))

/-- No angular projection or radial substitution remains to be
justified on the actual Cartesian kernel with a compact energy mask. -/
theorem retained_weyl_band_mode (e L : ℝ) (j ℓ : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    {E : ℝ × ℝ → ℝ} {W : ℝ} (hE : Continuous E) (hB : ∀ p, |E p| ≤ 1)
    (hS : ∀ U V : ℝ, 0 < U → 0 < V → E (U,V) ≠ 0 → U < W^2 ∧ V < W^2)
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (η l u : ℝ)
    (h g : TubeAngularL2) {v f : ℝ → ℂ} (hvm : Continuous v) (hfm : Continuous f)
    (hv : MemLp v 2) (hf : MemLp f 2) :
    retainedWeylBand e L j χTube ζ χz χg E R q η l u h (angularZonalProj ℓ g) v f =
      retainedOriginalModePair e L j ℓ χTube ζ χz χg E R q η l u W
        (fun U => conj (retainedRescale (R*q^2) v U)) (retainedRescale (R*q^2) f) *
      inner ℂ h (angularZonalProj ℓ g) := by
  let K := R*q^2
  let M (p : ℝ × ℝ) := (E (p.1/K,p.2/K):ℂ)
  have hK : 0 < K := by unfold K; positivity
  have hM : Continuous M := by unfold M; fun_prop
  have hMB (p : ℝ × ℝ) : ‖M p‖ ≤ 1 := by
    rw [show M p = (E (p.1/K,p.2/K):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact hB _
  have hb : 0 < shearB e := by unfold shearB; positivity
  rw [retainedWeylBand,retainedOriginalModePair,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro τ _
  dsimp only
  rw [← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [retained_weyl_energy_pair hb (one_div_pos.mpr hR) (show 0 < R*q^2 from hK)
    τ t (M:=fun p => (E (p.1/(R*q^2),p.2/(R*q^2)):ℂ)) hM.measurable hMB
    ℓ h g hvm.measurable hfm.measurable hv hf,← mul_assoc]
  apply congrArg (· * inner ℂ h (angularZonalProj ℓ g))
  let F (p : ℝ × ℝ) := M (K*p.1,K*p.2) *
    ((4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency (1/R) τ)^2)⁻¹ *
    retainedRadialGaussian (shearB e) (1/R) τ t K p.1 p.2 ℓ *
      (conj (retainedRescale K v p.1)*retainedRescale K f p.2)
  have hF : Continuous F := by
    have hG := retained_gaussian_continuous (shearB e) (1/R) τ t K ℓ
    exact ((hM.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (K*p.1,K*p.2))).mul
      continuous_const |>.mul hG).mul (by unfold retainedRescale; fun_prop)
  have hM' (U V : ℝ) : M (K*U,K*V) = (E (U,V):ℂ) := by
    unfold M
    simp only [mul_div_cancel_left₀ _ hK.ne']
  have hF' (U V : ℝ) (hU : 0 < U) (hV : 0 < V) (hn : F (U,V) ≠ 0) :
      U < W^2 ∧ V < W^2 := by
    apply hS U V hU hV
    intro h0
    exact hn (by simp only [F,hM',h0,Complex.ofReal_zero,zero_mul])
  unfold retainedScalarPair
  refine Eq.trans (congrArg (_ * ·) (retained_uv_box hF hF')) ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [F,hM',retainedOriginalModeValue,retainedOriginalMask,K]
  push_cast
  ring

#print axioms retained_weyl_band_mode
end Wigner.Opposing.Tube
