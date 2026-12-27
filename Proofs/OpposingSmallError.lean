module
public import OpposingSmallFamily

@[expose] public section

/-! Uniform error for the actual Cartesian kernel on the selected
output disk and input annulus. The spatial derivative estimates and
separation conditions follow from the compact low-frequency window. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Metric InverseCutoff OpposingGlobal OpposingGlobal.Swap
open OpposingTemporal.Stationary.Low Wigner.Opposing.Tube
open scoped SchwartzMap

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {β M q a R s γ₀ C ε δ μ A : ℝ} {k : ℕ} {Y : PhysOp 4}

def GaussianBand (ν : Measure Ω) (β M q a R s γ₀ C : ℝ)
    (k : ℕ) (B : Space Four →L[ℂ] Space Four) : Prop :=
  ∃ (z t : Ω → ℝ) (E : Ω → ℂ),
    DampedPairing ν β M q (2*R) z t E (fun _ => spatialMasks s a R) B ∧
    (∀ u, z u ∈ times) ∧ (∀ u, 0 < t u) ∧
    (∀ u, |gamma β (q*z u) (t u)| ≤ γ₀) ∧
    (∀ u, ‖E u‖ ≤ C * (1/2:ℝ)^k * (M*q)^2)

def GaussianShell (ν : Measure Ω) (β a R s γ₀ C : ℝ)
    (hM : 0 < M) (hq : 0 < q) (Y : PhysOp 4) : Prop :=
  ∃ (S : Finset ℕ) (B : ℕ → Space Four →L[ℂ] Space Four),
    (∀ f, scaler 4 hM (Y f) =
      ∑ k ∈ S, B k (scaler 4 (show 0 < q^2*M by positivity) f)) ∧
    (∀ k ∈ S, GaussianBand ν β M q a R s γ₀ C k (B k))

theorem uniform_decomposition (w : LowWindow β δ μ A a R)
    (hs : 0 < s) (hg : γ₀ ≤ δ) (ν : Measure Ω) (C : ℝ) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ M q : ℝ, ∀ (hM : 0 < M) (hq : 0 < q),
      1 ≤ M*q → q ≤ δ → ∀ Y : PhysOp 4, GaussianShell ν β a R s γ₀ C hM hq Y →
        Decomposes ν (EuclideanSpace.basisFun (Fin 4) ℝ) β a R s γ₀ C J hM hq Y := by
  obtain ⟨J,hJ,h⟩ := family_jet w hs (EuclideanSpace.basisFun (Fin 4) ℝ) 3
  refine ⟨J,hJ,fun M q hM hq hL hq' Y hy => ?_⟩
  obtain ⟨S,B,hb,hd⟩ := hy
  refine ⟨S,B,hb,fun k hk => ?_⟩
  obtain ⟨z,t,E,hp,hz,ht,hγ,he⟩ := hd k hk
  refine ⟨z,t,E,(fun u => cartFamily hs a R β M q (z u) (t u)),hp,
    (fun _ _ _ _ => rfl),hz,ht,hγ,he,fun u y hy => ?_⟩
  exact h M q (z u) (t u) hM hq hL hq' (hz u) ((hγ u).trans hg) y hy

theorem uniform_error (w : LowWindow (paperB ε) δ μ A a R)
    (hc : SupportChoice A R (shellInner ε a) s γ₀)
    (hg : γ₀ ≤ δ) (hC : 0 ≤ C) (ν : Measure Ω) [IsFiniteMeasure ν] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, ∀ hM : 0 < M, ∀ (Q : ℕ → ℝ) (I : Finset ℕ),
      ∀ hq : ∀ j ∈ I, 0 < Q j, (∀ j ∈ I, Q j ≤ δ) →
      (∀ j ∈ I, (2:ℝ)^j ≤ M*Q j) → ∀ H : ℕ → PhysOp 4,
      (∀ j, ∀ hj : j ∈ I, GaussianShell ν (paperB ε) a R s γ₀ C hM (hq j hj)
        (smallOutput (diskPosition s M) H (annularPosition a R M ∘ Q) j)) →
      (∑ j ∈ I, ‖(transform 4 ε (annularPosition a R M (Q j))).comp
        (smallOutput (diskPosition s M) H (annularPosition a R M ∘ Q) j)‖) ≤ D := by
  obtain ⟨J,hJ,hd⟩ := uniform_decomposition w hc.out_pos hg ν C
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hE := errorCost_nonneg ν b (shellInner_pos ε w.inner) (2*R)
    (zero_le_one.trans w.initial.one) hC hJ
  refine ⟨4 * errorCost ν b (shellInner_pos ε w.inner) (2*R) A C J,
    mul_nonneg (by norm_num) hE,fun M hM Q I hq hq' hL H h => ?_⟩
  refine actual_error (ν := ν) (b := b) w hc hg hC hJ hM Q I hq hq' hL H ?_
  intro j hj
  exact hd M (Q j) hM (hq j hj) ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (hL j hj))
    (hq' j hj) _ (h j hj)

#print axioms uniform_decomposition
#print axioms uniform_error
end Flandrin.OpposingCutoff.Small
