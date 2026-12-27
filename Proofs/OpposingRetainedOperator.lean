module
public import OpposingRetainedWeylSum

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingShell Flandrin.OpposingGlobal
open Flandrin.OpposingTemporal.Stationary.Low Wigner.PaperOneTrapasso
open scoped SchwartzMap InnerProductSpace ContDiff

theorem retained_test_positive (f : 𝓢(ℝ,ℂ)) (hp : ∀ u, u ≤ 0 → f u = 0) :
    f.toLp 2 volume ∈ positiveEnergy := by
  rw [positiveEnergy_mem]
  apply Lp.ext
  filter_upwards [pos_ae positiveMask (f.toLp 2 volume),f.coeFn_toLp two_ne_zero volume] with u hu hf
  rw [hu,hf]
  by_cases h : u ∈ Ioi (0:ℝ)
  · simp [positiveMask,h]
  · simp [positiveMask,h,hp u (not_lt.mp h)]

/-- The two normalized radial test factors in the Cartesian Weyl
pairing are arbitrary smooth compact data on positive energies. -/
def RetainedWeylRealization (e L : ℝ) (j : ℕ) (χTube ζ χI χH χg : ℝ → ℝ)
    (E : ℝ × ℝ → ℝ) (R l u : ℝ) (s t : Finset ℕ) (w : ℕ → Finset ℕ) (T : PhysOp 4) : Prop :=
  ∀ (ℓ : ℕ) (h g : TubeAngularL2) (v f : 𝓢(ℝ,ℂ)),
    HasCompactSupport (v:ℝ → ℂ) → HasCompactSupport (f:ℝ → ℂ) →
    (∀ x, x ≤ 0 → v x = 0) → (∀ x, x ≤ 0 → f x = 0) →
    ⟪retainedPhysicalTensor h (v.toLp 2 volume),
      T (retainedPhysicalTensor (angularZonalProj ℓ g) (f.toLp 2 volume))⟫_ℂ =
    retainedWeylSum e L j χTube ζ χI χH χg E R l u s t w h (angularZonalProj ℓ g) v f

/-- One Cartesian L² operator realizes all degrees simultaneously.
Its norm is independent of R and of the finite selection of bands.
The entries are the literal positive-quadrant Cartesian Weyl
integrals with the retained unequal-energy ratio mask. -/
theorem unequal_cartesian_dyadic_sum {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : UnequalGeometry e) (l u : ℝ),
    a.τ₀ ≤ l → 2*a.z₀ ≤ l → l ≤ u → u ≤ a.U₀ → 2*a.z₀ ≤ 1/2 → 2 ≤ a.U₀ →
    4*Real.sqrt (shearB e)*a.G₀ ≤ a.L →
    ∃ d : ℝ, 0 < d ∧
    ∀ (j : ℕ) (left : Bool) (ε E₁ C₁ C₀ : ℝ),
      j ≤ 2 → 0 < ε → a.E < E₁ → C₁ < C₀ → C₀ ≤ a.M₀^2 →
    ∀ χTube ζ χI χH χg : ℝ → ℝ,
      ContDiff ℝ ∞ χTube → tsupport χTube ⊆ Icc (-d) d → ContDiff ℝ ∞ ζ →
      (∀ x, |x| ≤ 1 → ζ x = 1) → (∀ x, 2 ≤ |x| → ζ x = 0) →
      ContDiff ℝ ∞ χI → ContDiff ℝ ∞ χH → ContDiff ℝ ∞ χg →
      (∀ x, χg x ≠ 0 → 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    ∀ (s t : Finset ℕ) (w : ℕ → Finset ℕ),
      (∀ m ∈ t, (unequalQ m)^2 ≤ R ∧ a.τ₀ ≤ unequalQ m/2 ∧ 1/unequalQ m ≤ r) →
    ∃ T : PhysOp 4, ‖T‖ ≤ C ∧ RetainedWeylRealization e a.L j χTube ζ χI χH χg
      (retainedRatioPanel a.E a.ρ left ε E₁ C₁ C₀) R l u s t w T := by
  classical
  obtain ⟨r,hr,hGeo⟩ := unequal_original_dyadic_sum he
  refine ⟨r,hr,?_⟩
  intro a l u hτ hl hlu hu hl' hu' hL
  obtain ⟨d,hd,hData⟩ := hGeo a l u hτ hl hlu hu hl' hu' hL
  refine ⟨d,hd,?_⟩
  intro j left ε E₁ C₁ C₀ hj hε hE hC hBox χTube ζ χI χH χg hTube hTubeS hζ hζ1 hζ0 hI hH hg hγ
  obtain ⟨C,hC0,hRows⟩ := hData j left ε E₁ C₁ C₀ hj hε hE hC hBox χTube ζ χI χH χg
    hTube hTubeS hζ hζ1 hζ0 hI hH hg hγ
  refine ⟨C,hC0,?_⟩
  intro R hR s t w ht
  have hR0 := zero_lt_one.trans_le hR
  choose I H hi hh hn using (fun ℓ : ℕ => hRows R ℓ hR s t w ht)
  let P (ℓ : ℕ) := retainedDyadicOp hR0 s t w (I ℓ) (H ℓ)
  have hP (ℓ : ℕ) : ‖P ℓ‖ ≤ C := retained_dyadic_norm hR0 (hn ℓ)
  obtain ⟨T,hT,hpair⟩ := retained_harmonic_operator hC0 hP
  refine ⟨T,hT,?_⟩
  intro ℓ h g v f hv hf hvp hfp
  have hcont := retainedRatioPanel_continuous a.E a.ρ left ε E₁ C₁ C₀
  obtain ⟨hb,hs⟩ := retained_ratio_box a left hE hC hBox ε
  exact (hpair ℓ h g ⟨_,retained_test_positive v hvp⟩ ⟨_,retained_test_positive f hfp⟩).trans
    (retained_weyl_sum_entry (hi ℓ) (hh ℓ) hcont hb hs hR0 h g v f hv hf).symm

#print axioms retained_test_positive
#print axioms unequal_cartesian_dyadic_sum
end Wigner.Opposing.Tube
