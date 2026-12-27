module
public import OpposingTemporalLocalGeometry
public import OpposingTemporalLocalOrdinary

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Local
open MeasureTheory Real Set Filter
open scoped ContDiff Interval Topology

variable {a b c d z₀ z₁ r μ A ε η T : ℝ} {ι : Type}
  {q : Setup a b c d z₀ z₁ r μ A} {ρ : ι → ℝ} {α γ : ι → ℝ → ℝ} {φ : ι → ℝ → ℝ → ℝ}

namespace Data

variable (h : Data q ρ α γ φ ε η)
include h

/-- Include the whole retained frequency band as an index of the family. -/
theorem physical_control (u v l k : ℝ) :
    Control ([[a,b]] ×ˢ box u v l k) (fun j : ι × ↥(band (q.R ε)) =>
      Function.uncurry (physical (q.timeExt (α j.1)) (q.timeExt (γ j.1))
        (q.fieldExt (φ j.1)) (ρ j.1) j.2)) := by
  let J := ι × ↥(band (q.R ε))
  let S := [[a,b]] ×ˢ box u v l k
  have hS : IsCompact S := isCompact_uIcc.prod (box.compact _ _ _ _)
  have hw : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.1) := contDiff_fst
  have hz : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.1) := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.2) := contDiff_snd.comp contDiff_snd
  have hm : MapsTo (fun p : ℝ × Plane => p.2.1) S (Icc l k) := fun _ hp => hp.2.1
  have cw := Control.fixed J hS hw
  have cz := Control.fixed J hS hz
  have ct := Control.fixed J hS ht
  have ca := ((h.alpha.ext_compact q.timeMap q.time isCompact_Icc).pull hS hz hm).pre
    (fun j : J => j.1)
  have cc := ((h.gamma.ext_compact q.timeMap q.time isCompact_Icc).pull hS hz hm).pre
    (fun j : J => j.1)
  have cf := (h.global_field.pull hS (ht.prodMk hw) (fun _ _ => mem_univ _)).pre
    (fun j : J => j.1)
  have cr := Control.const S (u:=fun j : J => ρ j.1^2) zero_le_one (fun j => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (h.pos _).le (h.le _))
  have cx := Control.const S (u:=fun j : J => (j.2:ℝ))
    (show 0 ≤ q.R ε + 1 by linarith [q.R_one h.phase_nn]) (fun j => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr j.2.property)
  exact (((cz.sub (ca.mul ct)).sub ((cc.mul cr).mul cw)).add cf).sub (cx.mul ct)

theorem regular (n : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ i, ∀ x ∈ band (q.R ε), ∀ w ∈ [[a,b]],
      Stationary.regular (box c d z₀ z₁) B n
        (physical (q.timeExt (α i)) (q.timeExt (γ i)) (q.fieldExt (φ i)) (ρ i) x w) := by
  obtain ⟨B,hB,hb⟩ := (h.physical_control c d z₀ z₁).regular (fun j => h.model j.1) n
  exact ⟨B,hB,fun i x hx => hb (i,⟨x,hx⟩)⟩

theorem raw (u v l k : ℝ) (n : ℕ) :
    ∃ G, 0 ≤ G ∧ ∀ i, ∀ x ∈ band (q.R ε), ∀ w ∈ [[a,b]],
      Ordinary (box u v l k) 1 w n G
        (rawPhase (q.timeExt (α i)) (q.timeExt (γ i)) (q.fieldExt (φ i)) (ρ i) x) := by
  obtain ⟨G,hG,hg⟩ := (h.physical_control u v l k).raw.ordinary n
  exact ⟨G,zero_le_one.trans hG,fun i x hx => hg (i,⟨x,hx⟩)⟩

end Data

end Flandrin.OpposingTemporal.Stationary.Local
