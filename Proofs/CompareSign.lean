module
public import CompareSwitch

@[expose] public section

/-! A single orientation of the rank-one estimate suffices for both
orders of scales in the opposing-shear problem. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open scoped Topology Matrix.Norms.Operator Real ENNReal

theorem modeScalarInput.neg {e : ℝ} (h : modeScalarInput e) : modeScalarInput (-e) := by
  let q := fun g : SpGroup 1 => switchMode e * g * (switchMode e)⁻¹
  have hq : Continuous q := (continuous_const.mul continuous_id).mul continuous_const
  have hm (g k : SpGroup 1) : q (g*k) = q g * q k := by
    unfold q
    group
  have hb {ρ : ℝ} (hρ : 0 < ρ) :
      let A := windowRatio Measure.haar Measure.haar q (spWindow 1 ρ)
      A ≠ 0 ∧ A ≠ ∞ :=
    windowRatio_bounds Measure.haar Measure.haar (spWindow_compact 1 1)
      (spWindow_haar 1 one_pos).1 hq (spWindow_compact 1 ρ)
      (spWindow_compact 1 ρ).measurableSet (spWindow_haar 1 hρ).1 (spWindow_haar 1 hρ).2
  obtain ⟨ρ,r₀,L,hρ,hr₀,_,hs⟩ := h
  obtain ⟨σ,hσ,hσρ,hprod⟩ := spWindow_product 1 hρ
  obtain ⟨u,hu,hwin⟩ := mode_window 1 e hσ
  obtain ⟨h₁,h₂⟩ := hb hσ
  have h₃ := (hb hρ).2
  have h₄ : ENNReal.ofReal (L^2)+1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  obtain ⟨C,hC,hc⟩ := absorb_window h₁ h₂ (ENNReal.mul_ne_top h₄ h₃)
  refine ⟨1,min 1 (min r₀ (u/2)),C,one_pos,by positivity,hC,?_⟩
  intro R r hR hr hr' n a b s f hf hsupport _
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  obtain ⟨hr₃,hr₄⟩ := le_min_iff.mp hr₂
  obtain ⟨A,_,hbump⟩ := normalizedOdd_local
  have hψ (p : MaskIndex) : LocalBump (largerProfile R r n p) A :=
    hbump R r hR hr hr₁ n p.1
  have hχ (p : MaskIndex) : LocalBump (smallerProfile R r n p) A :=
    hbump R r hR hr hr₁ n (p.1+p.2)
  let K := maskKernel s (largerProfile R r n) (smallerProfile R r n) a b r
  have hK : Measurable K := measurable_from_prod_countable_right fun p =>
    (maskWeight_cont (hψ p) (hχ p) a b r).measurable
  have hsmall (x : MaskPoint s) (hx : K x ≠ 0) :=
    let hz := maskArgs_small hr x.1 (maskWeight_support (hψ x.1) (hχ x.1)
      a b r (z := x.2) hx)
    (hwin (maskArgs r x.1 x.2) (hz.1.trans (by linarith)) (hz.2.trans (by linarith))).1
  have hw := (spWindow_compact 1 1).measurableSet
  obtain ⟨hw₀,hw₁⟩ := spWindow_haar 1 one_pos
  have ha := weighted_scalar_lift Measure.haar Measure.haar hq.measurable
    (spWindow_compact 1 ρ).measurableSet (spWindow_compact 1 σ).measurableSet hw hw₀ hw₁
    (modeSurface_cont e).measurable hK hf
    (fun g hg x hx => ⟨hprod _ hg _ (hsmall x hx),hm g _⟩)
    ((hs R r hR hr hr₃ n a b s).shrink (spWindow_mono hσρ))
  have he : q ∘ maskMap s (modeSurface e) r = maskMap s (modeSurface (-e)) r :=
    funext fun x => switchMode_surface e _
  rw [he] at ha
  rw [← local_mass_support hw hsupport]
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans (hc _ _ ha)

theorem modeScalarInput.both {e : ℝ} (h : modeScalarInput e) (d : ℕ) :
    SpProfileInput (shearAxis d e) (shearAxis d (-e)) ∧
    SpProfileInput (shearAxis d (-e)) (shearAxis d e) :=
  ⟨h.profiles d,by simpa only [neg_neg] using h.neg.profiles d⟩

#print axioms modeScalarInput.both
end Flandrin.Graph
