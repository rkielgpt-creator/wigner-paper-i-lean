module
public import OpposingTinyRatioIntegrated

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
open Flandrin.OpposingByParts
namespace TinyRatio
attribute [local instance] Measure.Subtype.measureSpace


variable {e a b c d r δ μ A K : ℝ}

theorem fixed_angle (h : Chart (shearB e) a b c d r δ μ A) (hK : 0 ≤ K) :
    ∃ ε t, 0 < ε ∧ 0 < t ∧ 2*ε ≤ δ ∧ ε ≤ 1/(8*shearB e) ∧
    ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
      (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
      (∀ i, (f i).rho ≤ t*(f i).q ∧ (f i).eta ≤ K*(f i).rho) →
      (∀ i, |(f i).theta| ≤ 2*π) →
      ∃ C, 0 ≤ C ∧ ∀ i n, Bound a b (resonantShell e j χ (H i) n (f i))
        (C*((f i).rho/(f i).q)/(f i).kappa) := by
  have hc := h.panel.margin.trans h.panel.right
  have hb := zero_lt_one.trans_le h.band.base
  have hQ := zero_lt_one.trans_le (cutoff_one hK hc b d)
  obtain ⟨v,u,T,hv,hvδ,hu,_,ht⟩ := h.tiny (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK)
  let ε := min (v/2) (min u (1/(40*shearB e)))
  have hε : 0 < ε := lt_min (half_pos hv) (lt_min hu (by positivity))
  have hεv : 2*ε ≤ v := by linarith only [show ε ≤ v/2 from min_le_left _ _]
  have hd := hεv.trans hvδ
  have hdu : ε ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hd40 : ε ≤ 1/(40*shearB e) := (min_le_right _ _).trans (min_le_right _ _)
  have hd8 : ε ≤ 1/(8*shearB e) :=
    hd40.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hd1 : ε ≤ 1 := by linarith [h.band.small]
  refine ⟨ε,(cutoff K b c d)⁻¹,hε,inv_pos.mpr hQ,hd,hd8,?_⟩
  intro I f H j L χ hs hh hχ hf hθ
  have hsmall (i : I) : cutoff K b c d*(f i).rho ≤ (f i).q ∧ (f i).eta ≤ K*(f i).rho :=
    ⟨(le_inv_mul_iff₀ hQ).mp (hf i).1,(hf i).2⟩
  have hsize (i : I) := small_scales hK hc (hs i).rho (hf i).2 (hsmall i).1
  obtain ⟨R,hRs,hRc,hRi⟩ := family_inverse h.panel h.band.base hd40 hK hs hsmall hθ
  obtain ⟨hFs,hFc⟩ := nonres_uniform_source_control_dot h.panel h.band hd hd8 hs j hχ hh
  let F (i : I) (x : VPoint) := source e j χ (H i) (Pars (f i),x)
  obtain ⟨S,hS,hi,hz⟩ := hh.space
  have hspace (i : I) (p : Physical) (hp : p ∉ S) (g : ℝ) : F i (p,g) = 0 :=
    source_zero (x:=(Pars (f i),p,g)) (hz i p hp g) e j χ
  have hann (i : I) (p : Physical) (g : ℝ) (hg : g ∉ gBand) : F i (p,g) = 0 :=
    source_zero (x:=(Pars (f i),p,g)) (hh.band i p g hg) e j χ
  have hv' (i : I × ↥gBand) : Valid v (slice f i) :=
    (((hs i.1).within i.2.property).valid hd1).mono hεv
  have ht' (i : I × ↥gBand) : Tiny (2*K) u (slice f i) := by
    refine ⟨(hsize i.1).1.trans ((hs i.1).upper.trans hdu),?_⟩
    change |(f i.1).eta*(i.2:ℝ)| ≤ 2*K*(f i.1).rho
    rw [abs_mul,abs_of_pos (hs i.1).eta,mul_comm,mul_assoc]
    exact mul_le_mul i.2.property.2 (hf i.1).2 (hs i.1).eta.le (by norm_num)
  obtain ⟨hdata,hscaled⟩ := ht _ (slice f) hv' ht'
  obtain ⟨C,hC,hg⟩ := integrated h hd hs hS hi hspace hann hFs hFc hRs hRc hRi
    (fun i => (hv' i).mono hvδ) hdata hscaled
  refine ⟨C,hC,?_⟩
  intro i n
  have hx := (hg i).const (wave (-(n:ℝ)*(f i).theta))
  rw [norm_wave,one_mul] at hx
  rw [nonres_physical_shell_eq_dot (χ:=χ) h.panel h.band hd (hs i) j n (hh.chartMask i)]
  apply hx.mono
  have hq := (hs i).q
  have hr := (hs i).rho
  have he := (hs i).eta
  have hl : 0 < (f i).lambda := mul_pos (zero_lt_one.trans_le (hs i).R) hq
  unfold nonresRateDot lowNonresScaleDot Params.kappa
  rw [max_eq_left (by linarith [(hsize i).2.1] : (f i).eta ≤ (f i).q)]
  exact le_of_eq (by field_simp)

#print axioms fixed_angle

end TinyRatio
end Flandrin.OpposingTemporal.Stationary.Low
