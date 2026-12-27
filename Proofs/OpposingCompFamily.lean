module
public import OpposingCompSlices

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace


def price (s : Params) := min 1 (√s.M)

theorem price_nonneg (s : Params) : 0 ≤ price s := le_min zero_le_one (sqrt_nonneg _)

def TinyOrUnit {ι : Type} (K u : ℝ) (f : ι → Params) :=
  (∀ i, (f i).rho ≤ u ∧ (f i).eta ≤ K*(f i).rho) ∨ (∀ i, (f i).rho = 1)

def UniformBound (a b c d e K u ε : ℝ) :=
  ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
    (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
    TinyOrUnit K u f → ∃ C, 0 ≤ C ∧ ∀ i n θ,
      Bound a b (harmonicFamily e j χ (H i) n (f i) θ) (C*price (f i))

variable {a b c d e r K : ℝ}

theorem harmonic_uniform (hp : Panel a b c d r) (e : ℝ) (hK : 0 ≤ K) :
    ∃ ε u, 0 < ε ∧ 0 < u ∧ UniformBound a b c d e K u ε := by
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  obtain ⟨w,u,hw,hu,hh⟩ := shell hp e hK
  let ε := min w (min (δ/2) (1/(8*shearB e)))
  have hβ := shear_pos e
  have he : 0 < ε := lt_min hw (lt_min (half_pos hb.radius) (by positivity))
  have hd : 2*ε ≤ δ := by
    have : ε ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε : ε ≤ 1/(8*shearB e) := (min_le_right _ _).trans (min_le_right _ _)

  refine ⟨ε,u,he,hu,?_⟩
  intro ι f H j L χ hs hH hχ ht
  let g (i : Slice ι) := withAngle (withG (f i.1) i.2.1) i.2.2.1
  let n (i : Slice ι) := i.2.2.2
  have h₁ (i : Slice ι) : Shell w L (g i) :=
    ((((hs i.1).within i.2.1.property).angle _).extend (min_le_left _ _))
  have h₂ := hh (Slice ι) g (family H) j n L χ h₁ (sliced hH) hχ
  have h₃ : ShellBounds a b e j χ n g (family H) price := by
    rcases ht with ht|ht
    · exact h₂.2.2.1 (fun i => ht i.1)
    · exact h₂.2.1 (fun i => ht i.1)
  obtain ⟨C,hC,hb'⟩ := h₃
  have h₄ := zero_le_one.trans hC
  refine ⟨4*C,by positivity,?_⟩
  intro i N θ
  rw [mul_assoc]
  apply harmonic_bound hp hb hd hε (hs i) (hH.chartMask i) j N hχ θ
    (mul_nonneg h₄ (price_nonneg _))
  exact fun t ht => hb' (i,⟨t,ht⟩,θ,N)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

