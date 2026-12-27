module
public import OpposingUnequalDyadic

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube

open Set MeasureTheory Wigner.PaperOneTrapasso
open scoped ContDiff SchwartzMap

/-- A physical radial operator at a fixed harmonic. This equality
retains the original Gaussian, the physical scalar and both cutoffs. -/
def UnequalRealization (e L : ℝ) (j : ℕ) (χTube ζ χz χg : ℝ → ℝ)
    (χroot : SeparatedAmplitudeChartDot → ℝ) (q R η n G l u W : ℝ)
    (T : PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot) : Prop :=
  ∀ f v : 𝓢(ℝ,ℂ), HasCompactSupport (f : ℝ → ℂ) →
    ∀ hV : HasCompactSupport (v : ℝ → ℂ),
    inner ℂ (v.toLp 2 volume) (T (f.toLp 2 volume)) =
      (Real.pi:ℂ) * separatedOriginalPhysicalBandPairDot e L j χTube ζ χz χg χroot
        q R η n G l u W (separatedConjugateSchwartzDot v hV) f

private theorem unequal_realize {e L : ℝ} {j : ℕ} {χTube ζ χz χg : ℝ → ℝ}
    {χroot : SeparatedAmplitudeChartDot → ℝ} {q R η n G l u W cap : ℝ}
    (h : SeparatedPhysicalOutputRowBoundDot e L j χTube ζ χz χg χroot q R η n G l u W cap) :
    ∃ T : PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot,
      ‖T‖ ≤ cap ∧ UnequalRealization e L j χTube ζ χz χg χroot q R η n G l u W T := by
  obtain ⟨D,_,_,hD,hPair⟩ := h
  exact ⟨finiteKernelOperatorDot D,hD,hPair⟩

/-- Uniform summation at each fixed harmonic, before any supremum
over harmonics. Both finite masks are arbitrary. The norm sum allows
a different unitary energy rescaling at each high frequency. -/
theorem unequal_physical_dyadic_sum (e : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : UnequalGeometry e) (l u : ℝ),
    a.τ₀ ≤ l → 2*a.z₀ ≤ l → l ≤ u → u ≤ a.U₀ → 2*a.z₀ ≤ 1/2 → 2 ≤ a.U₀ →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (j : ℕ) (left : Bool) (ε E₁ C₁ C₀ : ℝ),
      j ≤ 2 → 0 < ε → a.E < E₁ → C₁ < C₀ → C₀ ≤ a.M₀^2 →
    ∀ χTube ζ χI χH χg : ℝ → ℝ,
      ContDiff ℝ ∞ χTube → ContDiff ℝ ∞ ζ →
      (∀ x, |x| ≤ 1 → ζ x = 1) → (∀ x, 2 ≤ |x| → ζ x = 0) →
      ContDiff ℝ ∞ χI → ContDiff ℝ ∞ χH → ContDiff ℝ ∞ χg →
      (∀ x, χg x ≠ 0 → 2*a.g₀ ≤ |x| ∧ |x| ≤ a.G₀) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R n : ℝ), 1 ≤ R →
    ∀ (s t : Finset ℕ) (w : ℕ → Finset ℕ),
      (∀ k ∈ s, 1 ≤ R*unequalEta k ∧ unequalEta k*a.G ≤ δ) →
      (∀ m ∈ t, (unequalQ m)^2 ≤ R ∧ a.τ₀ ≤ unequalQ m/2 ∧ 1/unequalQ m ≤ r ∧
        ∀ k ∈ w m, 1 ≤ R*(unequalQ m)^2*unequalEta k ∧ unequalEta k*a.G ≤ δ) →
    ∃ (I : ℕ → PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot)
      (H : ℕ → ℕ → PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot),
      (∀ k ∈ s, UnequalRealization e a.L j χTube ζ χI χg (a.shellRatio left ε E₁ C₁ C₀)
        1 R (unequalEta k) n a.G l u a.W (I k)) ∧
      (∀ m ∈ t, ∀ k ∈ w m, UnequalRealization e a.L j χTube ζ χH χg
        (a.shellRatio left ε E₁ C₁ C₀) (unequalQ m) R (unequalEta k) n a.G
        (1/2) 2 a.W (H m k)) ∧
      (∑ k ∈ s, ‖I k‖) + (∑ m ∈ t, ∑ k ∈ w m, ‖H m k‖) ≤ C := by
  classical
  obtain ⟨r,hr,hGeo⟩ := unequal_physical_rows e
  refine ⟨r,hr,?_⟩
  intro a l u hτ hl hlu hu hl' hu'
  obtain ⟨δ,hδ,hRows⟩ := hGeo a l u hτ hl hlu hu hl' hu'
  refine ⟨δ,hδ,?_⟩
  intro j left ε E₁ C₁ C₀ hj hε hE hC hBox χTube ζ χI χH χg hTube hζ hζ1 hζ0 hI hH hg hγ
  obtain ⟨Ci,Ch,hCi,hCh,hi,hh⟩ := hRows j left ε E₁ C₁ C₀ hε hE hC hBox
    χTube ζ χI χH χg hTube hζ hζ1 hζ0 hI hH hg hγ
  refine ⟨2*Ci+4*Ch,by positivity,?_⟩
  intro R n hR s t w hs ht
  have hIrow (k : ℕ) (hk : k ∈ s) := unequal_realize
    (hi R (unequalEta k) n hR (unequalEta_mem k).1 (unequalEta_mem k).2
      (hs k hk).1 (hs k hk).2)
  have hHrow (m : ℕ) (hm : m ∈ t) (k : ℕ) (hk : k ∈ w m) := unequal_realize
    (hh (unequalQ m) R (unequalEta k) n (unequalQ_one_le m) (ht m hm).1
      (unequalEta_mem k).1 (unequalEta_mem k).2 ((ht m hm).2.2.2 k hk).1
      (ht m hm).2.1 (ht m hm).2.2.1 ((ht m hm).2.2.2 k hk).2)
  choose! I hIN hIP using hIrow
  choose! H hHN hHP using hHrow
  refine ⟨I,H,hIP,hHP,add_le_add ?_ ?_⟩
  · exact (Finset.sum_le_sum hIN).trans (unequal_eta_sum hCi s (fun k hk => (hs k hk).1))
  · exact (Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (hHN m hm))).trans
      (unequal_high_sum hj hCh t w (fun m hm k hk => ((ht m hm).2.2.2 k hk).1))

/-- The same bound survives arbitrary contractive changes of radial
coordinates on the left and right, including the physical dilations
that depend on the high dyadic scale. -/
theorem unequal_rescaled_sum_norm {s t : Finset ℕ} {w : ℕ → Finset ℕ}
    {I : ℕ → PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot}
    {H : ℕ → ℕ → PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot}
    {C : ℝ} (h : (∑ k ∈ s, ‖I k‖) + (∑ m ∈ t, ∑ k ∈ w m, ‖H m k‖) ≤ C)
    (A B : ℕ → PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot)
    (hA : ∀ m, ‖A m‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1) :
    ‖(∑ k ∈ s, (A 0).comp ((I k).comp (B 0))) +
      (∑ m ∈ t, ∑ k ∈ w m, (A m).comp ((H m k).comp (B m)))‖ ≤ C := by
  have aux (m : ℕ) (T : PhysicalKernelL2Dot →L[ℂ] PhysicalKernelL2Dot) :
      ‖(A m).comp (T.comp (B m))‖ ≤ ‖T‖ := by
    calc
      _ ≤ ‖A m‖ * ‖T.comp (B m)‖ := (A m).opNorm_comp_le _
      _ ≤ 1 * (‖T‖ * 1) := mul_le_mul (hA m)
        ((T.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hB m) (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans h)
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => aux 0 (I k)))
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => aux m (H m k)))))

#print axioms unequal_physical_dyadic_sum
#print axioms unequal_rescaled_sum_norm
end Wigner.Opposing.Tube
