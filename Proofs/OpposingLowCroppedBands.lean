module
public import OpposingLowCroppedBound

@[expose] public section

/-! Once the complete smooth partition reproduces the radial form,
the entire scalar error consists of the bands with η < Kρ. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

theorem scalarFiberPair_filter (G : Params → ℕ → ℝ → ℝ → ℂ) (M : ℝ) (J : Finset Triple)
    (i : ℤ) (n : ℕ) (v f : Data ℝ) (P : Triple → Prop) [DecidablePred P] :
    scalarFiberPair G M J i n v f - scalarFiberPair G M (J.filter P) i n v f =
      scalarFiberPair G M (J.filter (fun p => ¬ P p)) i n v f := by
  rw [sub_eq_iff_eq_add',scalarFiberPair,scalarFiberPair,scalarFiberPair]
  rw [Finset.filter_comm (p:=P),Finset.filter_comm (p:=fun p => ¬ P p)]
  rw [Finset.sum_filter_add_sum_filter_not]

def CompleteLowGrid (e δ s T L c₀ l : ℝ) (j : ℕ)
    (ψE χ : ℝ → ℝ) (H : VAmplitude) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∀ I : Finset ℤ,
    (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) →
    ∃ J : Finset Triple,
      (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ ∧ dyadic p.2.2 ≤ 1) ∧
      let ψ := fun τ => retainedCut (τ/l)
      let m := fun i => actualShell e M (1/2) l L c₀ ψ (dyadic i)
      ∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
        (∀ᵐ V, V < tinyEnergy M (dyadic i) → (f:Data ℝ) V = 0) →
        retainedLowPair e M (dyadic i) s T 1 j χ (m i) ℓ (v:Data ℝ) (f:Data ℝ) =
        scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v f

def ComparableSquare (e δ K L c₀ l : ℝ) (j : ℕ)
    (ψE χ : ℝ → ℝ) (H : VAmplitude) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, 1 ≤ M → ∀ I : Finset ℤ,
    (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) →
    ∀ J : Finset Triple, (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ ∧
      dyadic p.2.2 ≤ 1 ∧ dyadic p.2.1 < K*dyadic p.2.2) →
      let ψ := fun τ => retainedCut (τ/l)
      SquarePair I (fun i ℓ v f =>
        scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v (tinyUpper M i f)) B

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ K L c₀ l : ℝ}

theorem square_bounds_of_comparable {j : ℕ} {ψE χ : ℝ → ℝ} {H : VAmplitude}
    (hg : CompleteLowGrid e δ s T L c₀ l j ψE χ H)
    (hc : ComparableSquare e δ K L c₀ l j ψE χ H) :
    LowSquareBounds e δ s T K L c₀ l j ψE χ H := by
  obtain ⟨B,hB,hb⟩ := hc
  refine ⟨B,hB,?_⟩
  intro M hM I hI
  obtain ⟨J,hJ,hfull⟩ := hg M hM I hI
  let P := fun p : Triple => K*dyadic p.2.2 ≤ dyadic p.2.1
  refine ⟨J.filter P,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hi,he,_⟩ := hJ p (Finset.mem_filter.mp hp).1
    exact ⟨hi,he⟩
  · intro p hp
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
    exact ⟨(hJ p hm).2.2,hp⟩
  let R := J.filter (fun p => ¬ P p)
  have hr (p) (hp : p ∈ R) : p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ ∧
      dyadic p.2.2 ≤ 1 ∧ dyadic p.2.1 < K*dyadic p.2.2 := by
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,he,hρ⟩ := hJ p hm
    exact ⟨hi,he,hρ,lt_of_not_ge hp⟩
  intro ψ m
  refine (hb M hM I hI R hr).congr ?_
  intro i hi ℓ v f
  rw [hfull i hi ℓ v _ (tiny_sections M i f).2.2.2.2.1,scalarFiberPair_filter]

end Flandrin.OpposingTemporal.Stationary.Low
