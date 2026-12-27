module
public import WalkWindow
public import WalkModulation
public import WalkStrong

@[expose] public section

/-!
# Coherent visibility on every open set
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 99-105 at d453a6b7. Pull back by the displacement at one
interior point. The remaining vertical displacement is a pure modulation.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Real Filter Topology Set

theorem probe_overlap {h : ℝ} (hh : 0 < h) {U : Set ℂ} (ho : IsOpen U)
    (hne : U.Nonempty) {u : WaveSpace} (hu : u ≠ 0) :
    ∃ z ∈ U, inner ℂ (probe hh z) u ≠ 0 := by
  obtain ⟨c,hc⟩ := hne
  have hcont : Continuous (fun ξ : ℝ => c + vertical h ξ) := by
    unfold vertical
    fun_prop
  have hn : {ξ : ℝ | c + vertical h ξ ∈ U} ∈ 𝓝 (0:ℝ) :=
    hcont.continuousAt (ho.mem_nhds (by simpa [vertical] using hc))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hn
  by_contra! hall
  have he : disp h (-c) u = 0 := by
    apply window_interval hh (show -ε < ε by linarith)
    intro ξ hξ
    apply vertical_zero hh u c ξ
    apply hall
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hξ
  exact hu ((disp h (-c)).injective (he.trans (map_zero _).symm))

theorem continuous_probe {h : ℝ} (hh : 0 < h) : Continuous (probe hh) := by
  have hd : Continuous (fun z : ℂ => z / 2) := by fun_prop
  have hc := (continuous_parity hh).comp
    (hd.prodMk (continuous_const (y := parity h 0 (hermiteLp hh 0))))
  simpa only [Function.comp_def] using! hc

#print axioms probe_overlap
#print axioms continuous_probe
end Wigner.Walk
