module
public import WignerUniform
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-! Countable scales and the moving radial integral. -/
noncomputable section
namespace Wigner.Oval
open Set Real Filter Topology MeasureTheory Wigner.Fock
open scoped Pointwise

variable {X : Type*} [PseudoMetricSpace X]

theorem strip_scales (A : X → ℝ → WaveSpace → ℝ)
    (hc : ∀ R : ℝ, 0 < R → ∀ f, Continuous (fun x => A x R f))
    (hd : ∀ N : ℝ, ∀ x : X, ∀ ε : ℝ, 0 < ε →
      ∃ y, dist y x < ε ∧ ∃ R, N < R ∧ ∃ f, ‖f‖ = 1 ∧ 1 < A y R f) :
    let late := {x | ∀ N : ℝ, ∃ R, N < R ∧ 0 < R ∧ ∃ f, ‖f‖ = 1 ∧ 1 < A x R f}
    let sharp := {x | ∀ R, 0 < R → ∀ f, ‖f‖ = 1 → A x R f ≤ 1}
    IsGδ late ∧ late ∈ residual X ∧ (BaireSpace X → Dense late) ∧
      IsClosed sharp ∧ IsNowhereDense sharp := by
  intro late sharp
  let U := fun n : ℕ => {x | ∃ R : ℝ, n < R ∧ ∃ f, ‖f‖ = 1 ∧ 1 < A x R f}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨R,hR,f,hf,hx⟩
    exact ⟨{y | 1 < A y R f}, fun _ hy => ⟨R,hR,f,hf,hy⟩,
      isOpen_lt continuous_const (hc R ((Nat.cast_nonneg _).trans_lt hR) f), hx⟩
  have hu (n : ℕ) : Dense (U n) := by
    apply Metric.dense_iff.mpr
    intro x ε hε
    obtain ⟨y,hy,h⟩ := hd n x ε hε
    exact ⟨y,hy,h⟩
  have he : late = ⋂ n, U n := by
    ext x
    rw [mem_iInter]
    constructor
    · intro h n
      obtain ⟨R,hR,_,hw⟩ := h n
      exact ⟨R,hR,hw⟩
    · intro h N
      obtain ⟨n,hn⟩ := exists_nat_gt N
      obtain ⟨R,hR,hw⟩ := h n
      exact ⟨R,hn.trans hR,(Nat.cast_nonneg _).trans_lt hR,hw⟩
  have hs : sharp = (U 0)ᶜ := by
    ext x
    simp [sharp,U]
  rw [he,hs]
  exact ⟨IsGδ.iInter_of_isOpen ho,
    countable_iInter_mem.mpr fun i => residual_of_dense_open (ho i) (hu i),
    fun _ => dense_iInter_of_isOpen_nat ho hu,
    isClosed_compl_and_isNowhereDense_compl.mpr ⟨ho 0,hu 0⟩⟩

theorem strip_radial_continuous (r : X → ℝ → ℝ)
    (hr : Continuous (fun p : X × ℝ => r p.1 p.2)) (R : ℝ) (f : WaveSpace) :
    Continuous fun x => (∫ t in -π..π, ∫ u in 0..R * r x t,
        (u : ℂ) * wignerLp 1 f f (circleMap 0 u t)).re := by
  apply Complex.continuous_re.comp
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · unfold Function.uncurry
    apply Continuous.mul
    · fun_prop
    · apply (wignerLp_continuous zero_lt_one f f).comp
      unfold circleMap
      fun_prop
  · exact continuous_const.mul hr

end Wigner.Oval
