module
public import OpposingLowGapIdentity

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] interval_volume
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

variable {ζ : ℝ → ℂ} {E : Plane → ℂ} {c₀ : ℝ}

theorem Domain.remaining_family (h : Domain e a b c d r δ μ δ₀ K V)
    (hs : ∀ i, Shell δ₀ 1 (f i)) (hk : ∀ i, Scene (f i) K)
    (hl : 1 ≤ L) (hc : 0 < c₀) (hζ : Gate ζ) (hE : ContDiff ℝ ∞ E)
    (hh : ChartMask a b c d H) :
    MaskFamily a b c d (fun i => remainingMask (shearB e) c₀ L ζ E H (f i)) := by
  have hi : IsCompact (Icc (0:ℝ) L ×ˢ arena δ₀ K) :=
    isCompact_Icc.prod (arena_compact _ _)
  have hu (i : ι) := h.lift_mem (hs i) (hk i) hl
  have hm := hh.family hi (B:=profile (shearB e) c₀ ζ E)
    (fun _ hx => h.profile_smooth hζ hE hc hx) hu
  simp_rw [fun i => h.mask_eq (hs i) (hk i) hl hh hc ζ E]
  exact hm

/-- Resonant physical shell with both central deletions and the
small detuning and retained energy cutoffs. -/
def retained (e c₀ L : ℝ) (j : ℕ) (χ ζ : ℝ → ℂ) (E : Plane → ℂ)
    (H : VAmplitude) (R q η ρ : ℝ) (n : ℕ) :=
  harmonicShell e j χ (remainingMask (shearB e) c₀ L ζ E H ⟨R,q,η,1,ρ,0⟩) R q η ρ n

theorem retained_bound (hp : Panel a b c d r) (e K : ℝ) :
    ∃ δ, 0 < δ ∧ ∀ (L c₀ : ℝ) (j : ℕ) (χ ζ : ℝ → ℂ) (E : Plane → ℂ) (H : VAmplitude),
      1 ≤ L → 0 < c₀ → ContDiff ℝ ∞ χ → Gate ζ → ContDiff ℝ ∞ E → ChartMask a b c d H →
      ∃ C, 1 ≤ C ∧ ∀ R q η ρ : ℝ, 1 ≤ R → 0 < q → q ≤ δ → 0 < η → η ≤ δ →
        0 < ρ → ρ ≤ η → q ≤ K*η → 1/R ≤ q*η → ∀ n : ℕ,
        Bound a b (retained e c₀ L j χ ζ E H R q η ρ n) (C*(ρ/η)) := by
  obtain ⟨D,hD,hu⟩ := resonant_family hp e K
  obtain ⟨δ,μ,δ₀,V,h₀,hD',h⟩ := domain_exists hp e K hD
  refine ⟨δ₀,h₀,?_⟩
  intro L c₀ j χ ζ E H hL hc hχ hζ hE hh
  let ι := {s : Params // Shell δ₀ 1 s ∧ Scene s K}
  let f : ι → Params := Subtype.val
  have hs (i : ι) : Shell δ₀ 1 (f i) := i.property.1
  have hk (i : ι) : Scene (f i) K := i.property.2
  have hm := h.remaining_family hs hk hL hc hζ hE hh
  obtain ⟨C,hC,hb⟩ := hu ι 1 j χ _ f hχ hm (fun i => (hs i).extend hD') hk
  refine ⟨C,hC,?_⟩
  intro R q η ρ hR hq hq' he he' hr hr' hk' hl n
  let s : Params := ⟨R,q,η,1,ρ,0⟩
  have hv : Shell δ₀ 1 s :=
    ⟨le_rfl,hR,hq,hq',he,he',by simpa only [one_mul] using hl,
      by change |(1:ℝ)| ∈ Icc (1/2:ℝ) 2; norm_num,hr,hr'.trans (he'.trans h.le_one)⟩
  exact hb ⟨s,hv,hk',hr'⟩ n

end Flandrin.OpposingTemporal.Stationary.Low
