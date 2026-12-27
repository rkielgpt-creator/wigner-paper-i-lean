module
public import OpposingCutoffMultiplier
public import OpposingCutoffDual
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Paper I, supplement §6, Lemma 6.3 (quadratic cutoff).
The phase identity uses G = ∇Φ/(2π) and a matrix of coefficients a
for the homogeneous quadratic term (one half the Hessian). The Fourier
representation of the multiplier is proved in multiplier_fourier.
The explicit constant cost is uniform for |aᵢⱼ| ≤ B. The estimate holds for
arbitrary Schwartz cutoff and amplitude under the stated local identity.
-/
noncomputable section
namespace Flandrin.OpposingCutoff
open MeasureTheory Filter FourierTransform Real Topology LineDeriv
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι]

def quadraticPhase (Φ : V → ℝ) (G : V → V) (A : V → ℝ) : Prop :=
  ∀ (x w : V) (t : ℝ), Φ (x+t • w) = Φ x + t * (2*π*⟪w,G x⟫) + t^2 * A w

def packet (Φ : V → ℝ) (L : ℝ) (H : 𝓢(V,ℂ)) (x : V) : ℂ := wave (L*Φ x) * H x

variable {Φ : V → ℝ} {G : V → V} {A : V → ℝ} {L : ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem quadraticPhase.continuous (h : quadraticPhase Φ G A) (hA : Continuous A) :
    Continuous Φ := by
  have he : Φ = fun x => Φ 0 + 2*π*⟪x,G 0⟫ + A x := by
    ext x
    simpa only [one_smul,zero_add,one_mul,one_pow] using h 0 x 1
  rw [he]
  fun_prop

theorem packet_fourier (hΦ : quadraticPhase Φ G A) (hA : Continuous A)
    (Q H : 𝓢(V,ℂ)) (L : ℝ) (ξ : V) :
    𝓕 (multiplier Q L⁻¹ (packet Φ L H)) ξ =
      Q (L⁻¹ • ξ) * 𝓕 (packet Φ L H) ξ := by
  have hW : Continuous (fun x => wave (L*Φ x)) :=
    wave_continuous.comp (continuous_const.mul (hΦ.continuous hA))
  exact multiplier_fourier Q L⁻¹ (hW.mul H.continuous)
    (H.integrable.bdd_mul hW.aestronglyMeasurable (ae_of_all _ fun _ => (norm_wave _).le)) ξ

theorem conjugated (hΦ : quadraticPhase Φ G A) (hL : 0 < L)
    (Q H : 𝓢(V,ℂ)) (x : V) :
    multiplier Q L⁻¹ (packet Φ L H) x =
      wave (L*Φ x) * family G A Q H L⁻¹ x := by
  rw [family, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have he : L * Φ (x+L⁻¹ • w) = L * Φ x + (2*π*⟪w,G x⟫) + L⁻¹ * A w := by
    rw [hΦ x w L⁻¹]
    field_simp
  simp only [packet, he, wave_add, density]
  ring

theorem cutoff_memLp (hΦ : quadraticPhase Φ G A) (hG : Continuous G) (hA : Continuous A)
    (hL : 0 < L) (Q H : 𝓢(V,ℂ)) :
    MemLp (packet Φ L H - multiplier Q L⁻¹ (packet Φ L H)) 2 := by
  have hW : Continuous (fun x => wave (L*Φ x)) :=
    wave_continuous.comp (continuous_const.mul (hΦ.continuous hA))
  have h₁ : MemLp (packet Φ L H) 2 :=
    (H.memLp 2 two_ne_zero volume).of_le (f := packet Φ L H) (hW.mul H.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => by simp only [packet,norm_mul,norm_wave,one_mul,le_refl])
  have h₂ := family_memLp Q H hG hA L⁻¹
  have he : multiplier Q L⁻¹ (packet Φ L H) =
      fun x => wave (L*Φ x) * family G A Q H L⁻¹ x := funext (conjugated hΦ hL Q H)
  rw [he]
  exact h₁.sub (h₂.of_le (hW.aestronglyMeasurable.mul h₂.aestronglyMeasurable)
    (ae_of_all _ fun x => by simp only [norm_mul,norm_wave,one_mul,le_refl]))

theorem quadratic_cutoff (b : OrthonormalBasis ι ℝ V) {B : ℝ} {a : ι × ι → ℝ}
    (hΦ : quadraticPhase Φ G (quad b a)) (hG : Continuous G)
    (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) (n : ℕ) (Q H : 𝓢(V,ℂ))
    (hQ : flatOn G Q H 1) (hL : 1 ≤ L) :
    ltwo (packet Φ L H - multiplier Q L⁻¹ (packet Φ L H)) ≤
      cost b B n Q * L^(-(n:ℤ)) * jet b n H := by
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have he : ltwo (packet Φ L H - multiplier Q L⁻¹ (packet Φ L H)) =
      ltwo (family G (quad b a) Q H L⁻¹ - family G (quad b a) Q H 0) := by
    unfold ltwo
    apply congrArg Real.sqrt
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, conjugated hΦ hL', packet, hQ.initial, one_mul,
      ← mul_sub, norm_mul, norm_wave, norm_sub_rev (H x)]
  rw [he, zpow_neg,zpow_natCast,← inv_pow]
  exact family_taylor b hG hB ha n Q H hQ L⁻¹ (inv_nonneg.mpr hL'.le)

#print axioms packet_fourier
#print axioms conjugated
#print axioms cutoff_memLp
#print axioms quadratic_cutoff
end Flandrin.OpposingCutoff
