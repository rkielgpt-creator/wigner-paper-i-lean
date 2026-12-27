module
public import OpposingJoinFamily

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

def UniformSquare (a b c d e K : ℝ) : Prop :=
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (ι : Type) (f : ι → Params) (H : ι → VAmplitude) (j : ℕ) (L : ℝ) (χ : ℝ → ℂ),
      (∀ i, Shell ε L (f i)) → UniformChartMaskDot a b c d H → ContDiff ℝ ∞ χ →
      (∀ i, (f i).eta ≤ K*(f i).rho) →
      ∃ C : ℝ, 0 ≤ C ∧
      ∀ (M : ℝ) (I : Finset ℤ) (J : Finset Triple) (a₁ c₁ L₁ c₀ : ℝ) (j₁ : ℕ)
        (χ₁ ψ ψE : ℝ → ℝ) (H₀ : VAmplitude),
        0 < M → ChartMask a b c d (actualChart H₀) →
        let G := actualBand e a₁ c₁ L₁ c₀ j₁ χ₁ ψ ψE H₀
        (∀ p ∈ J, let s := dyadicParams M p;
                   p.1 ∈ I ∧ ∃ i, f i = s ∧ ∀ n, G s n = radialBand e j χ (H i) n s) →
        SquarePair I (fun i ℓ v g => scalarFiberPair G M J i (ℓ+1) v (tinyUpper M i g)) C

theorem remove_zero_fibers (G : Params → ℕ → ℝ → ℝ → ℂ) (M : ℝ)
    (J : Finset Triple) (i : ℤ) (n : ℕ) (v f : Data ℝ)
    (P : Triple → Prop) [DecidablePred P]
    (h : ∀ p ∈ J, ¬ P p → ∀ n u v, G (dyadicParams M p) n u v = 0) :
    scalarFiberPair G M J i n v f = scalarFiberPair G M (J.filter P) i n v f := by
  rw [← sub_eq_zero,scalarFiberPair_filter,scalarFiberPair]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  simp only [energyAction,h p h₁ h₂,zero_mul,integral_zero,mul_zero]

theorem family_square {a b c d e δ μ K : ℝ} {H : VAmplitude}
    (hb : Band (shearB e) δ μ) (hh : ChartMask a b c d (actualChart H))
    (hcmb : UniformSquare a b c d e K) :
    ∃ u : ℝ, 0 < u ∧ ∀ (j : ℕ) (L c₀ l : ℝ) (χ : ℝ → ℝ),
      16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1/24 → 0 < l → l ≤ 1/16 →
      5*c₀ ≤ u → 4*l ≤ u → ContDiff ℝ ∞ χ →
      ComparableSquare e δ K L c₀ l j (fun _ => 1) χ H := by
  classical
  obtain ⟨ε,hε,hu⟩ := hcmb
  let u := min ε (δ/2)
  have hd : 2*u ≤ δ := by linarith [show u ≤ δ/2 from min_le_right _ _]
  refine ⟨u,lt_min hε (half_pos hb.radius),?_⟩
  intro j L c₀ l χ hL hc hc' hl hl' hcε hlε hχ
  let ι := IndexFamily e u L K
  let A := chosenMask e L c₀ l H
  let G := chosenBand e L c₀ l j χ H
  have hf (i : ι) : Shell ε (L/(16*shearB e)) i.val := i.property.1.extend (min_le_left _ _)
  have hA := chosen_uniform hb hd hL hc hh K l
  obtain ⟨C,hC,h⟩ := hu ι Subtype.val (fun i => A i.val) j _ (Complex.ofRealCLM ∘ χ)
    hf hA (Complex.ofRealCLM.contDiff.comp hχ) (fun i => i.property.2)
  refine ⟨C,hC,?_⟩
  intro M hM I hI J hJ ψ
  let P (p : Triple) := ¬ ∀ n x y, G (dyadicParams M p) n x y = 0
  have hsel (p : Triple) (hp : p ∈ J.filter P) :
      p.1 ∈ I ∧ ∃ i : ι, i.val = dyadicParams M p ∧ ∀ n, G (dyadicParams M p) n =
        radialBand e j (Complex.ofRealCLM ∘ χ) (A i.val) n (dyadicParams M p) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hη,hr,hK⟩ := hJ p h₁
    exact ⟨hi,(chosen_capture (s:=dyadicParams M p) (K:=K) hb hd hL hc hc' hl hl' hcε hlε
      hh j χ hM (dyadic_pos _) (hI _ hi).2 (dyadic_pos _) hη
      (by change |(1:ℝ)| ∈ Icc _ _; norm_num) (dyadic_pos _) hr hK.le).resolve_left h₂⟩
  have hsq := h M I (J.filter P) (1/2) l L c₀ j χ ψ (fun _ => 1) H
    (zero_lt_one.trans_le hM) hh hsel
  have he (i : ℤ) (n : ℕ) (v g : positiveEnergy) :
      scalarFiberPair G M J i (n+1) v (tinyUpper M i g) =
      scalarFiberPair G M (J.filter P) i (n+1) v (tinyUpper M i g) :=
    remove_zero_fibers G M J i _ _ _ P (fun p _ hnp => not_not.mp hnp)
  change SquarePair I (fun i n v g => scalarFiberPair G M J i (n+1) v (tinyUpper M i g)) C
  simp only [he]
  exact hsq

end Flandrin.OpposingTemporal.Stationary.Low
