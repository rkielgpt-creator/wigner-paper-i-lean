module
public import AverageSymbol
public import TailAssembly

@[expose] public section

/-! The physical L² form ordering and operator norm in bp:split. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped SchwartzMap

def Represents (h : ℝ) (b : ℂ → ℂ) (G : WaveSpace →L[ℂ] WaveSpace) : Prop :=
  ∀ f k : 𝓢(ℝ, ℂ), inner ℂ (k.toLp 2) (G (f.toLp 2)) =
    ∫ z : ℂ, b z * wigner h f k z.re z.im

theorem Represents.unique {h : ℝ} {b : ℂ → ℂ} {G H : WaveSpace →L[ℂ] WaveSpace}
    (hG : Represents h b G) (hH : Represents h b H) : G = H := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure ℝ))
    (by norm_num)
  apply DFunLike.coe_injective
  apply hd.equalizer G.continuous H.continuous
  funext f
  apply ext_inner_left ℂ
  have he : (fun k : WaveSpace => inner ℂ k (G (f.toLp 2))) =
      fun k => inner ℂ k (H (f.toLp 2)) := by
    apply hd.equalizer (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    funext k
    exact (hG f k).trans (hH f k).symm
  exact congrFun he

private theorem split_closed (G E A : WaveSpace →L[ℂ] WaveSpace)
    (hs : ∀ f : 𝓢(ℝ, ℂ),
      let u : WaveSpace := f.toLp 2
      (inner ℂ u (G u)).re + 1/2 * (inner ℂ u (E u)).re ≤ ‖u‖^2 - (inner ℂ u (A u)).re)
    (f : WaveSpace) :
    (inner ℂ f (G f)).re + 1/2 * (inner ℂ f (E f)).re ≤ ‖f‖^2 - (inner ℂ f (A f)).re := by
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 2) (μ := (volume : Measure ℝ))
    (by norm_num)
  let S := {u : WaveSpace | (inner ℂ u (G u)).re + 1/2 * (inner ℂ u (E u)).re ≤
    ‖u‖ ^ 2 - (inner ℂ u (A u)).re}
  have hc : IsClosed S := by
    apply isClosed_le <;> fun_prop
  refine closure_minimal ?_ hc (hd f)
  rintro _ ⟨g,rfl⟩
  exact hs g

variable {r R δ ε : ℝ} {K : Set ℂ} {a b : ℝ → ℝ} {g : ℝ → ℂ → ℂ}

theorem strip_operator
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, RampChart R δ ε V W K t (a t) (b t) (g t))
    (hp : ∀ t, lineProjection t '' K ⊆ Icc (a t) (b t))
    (charts : ∀ t : ℝ, ∃ (U V : Set ℂ) (G : ℂ → ℂ → ℂ) (A B : ℂ → ℂ),
      IsOpen U ∧ IsOpen V ∧ Convex ℝ V ∧
      AnalyticOnNhd ℂ (Function.uncurry G) (U ×ˢ V) ∧
      AnalyticOnNhd ℂ A U ∧ AnalyticOnNhd ℂ B U ∧ MapsTo A U V ∧ MapsTo B U V ∧
      (t : ℂ) ∈ U ∧ (∀ x : ℝ, |x| ≤ R → (x : ℂ) ∈ V) ∧
      ∀ᶠ s : ℝ in 𝓝 t, EqOn (G s) (g s) V ∧ A s = ↑(a s) ∧ B s = ↑(b s))
    (hsmall : stripError R δ ε ≤ 1/2)
    (ha : ∀ t, -r ≤ a t) (hb : ∀ t, b t ≤ r)
    {h : ℝ} (hh : 0 < h) :
    ∃ G : WaveSpace →L[ℂ] WaveSpace,
      Represents h (ridgeAverage (cutGamma R a b g)) G ∧ ‖G‖ ≤ stripError R δ ε ∧
      ∀ f : WaveSpace, (inner ℂ f (G f)).re + 1/2 * quadratureTail hh r f ≤
        ‖f‖^2 - (∫ z in K, wignerLp h f f z).re := by
  have hf := interiorF_continuousOn_local charts
  have hG (p : ℝ × ℝ) : ‖cutGamma R a b g p‖ ≤ stripError R δ ε := by
    obtain ⟨_, _, ht⟩ := hc p.1
    exact ht.gamma_bound p.2
  let G := averageOp (gamma_measurable hf) hG hh
  refine ⟨G, averageOp_plane _ _ _, averageOp_norm _ _ _, ?_⟩
  have hs := split_closed G (exteriorOp hh r) (localization hh hk)
  have hl := hs (by
    intro u
    dsimp only
    rw [show G = averageOp (gamma_measurable hf) hG hh from rfl, averageOp_diagonal,
      exteriorOp, averageOp_diagonal, localization_inner]
    simp_rw [wignerLp_schwartz]
    exact strip_schwartz hk hc hp hf hsmall ha hb hh u)
  intro f
  specialize hl f
  rw [exteriorOp_diagonal, Complex.ofReal_re, localization_inner] at hl
  exact hl

#print axioms Represents.unique
#print axioms strip_operator
end Wigner.Strip.Interior
