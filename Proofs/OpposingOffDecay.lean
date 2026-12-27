module
public import OpposingOffModel

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {ι : Type} {a b β : ℝ}

theorem line_jets {A : ι → ℝ → ℂ} (h : Control (Icc a b) A) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ x ∈ Icc a b, ∀ j ≤ N,
      ‖iteratedDeriv j (A i) x‖ ≤ B := by
  obtain ⟨B,hB,hJ⟩ := h.up N
  refine ⟨B,zero_le_one.trans hB,fun i x hx j hj => ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv]
  apply le_trans ((iteratedFDeriv ℝ j (A i) x).le_opNorm _)
  simpa using hJ j hj i x hx

/-- Uniform repeated integration in W for all points of the normalized
chart. The amplitude may depend on the shell, angle and other variables. -/
theorem model_decay (ha : 0 < a) (hab : a ≤ b) (hb : 0 < β)
    {A : ι → ℝ → ℂ} (hA : ∀ i, ContDiff ℝ ∞ (A i)) (h : Control (Icc a b) A)
    (hz : ∀ i, ∃ S : Set ℝ, IsClosed S ∧ a ∉ S ∧ b ∉ S ∧ ∀ w ∉ S, A i w = 0)
    (M : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ p ∈ disk M, ∀ L : ℝ, 0 < L →
      ∀ θ : ℝ → ℝ, (∀ w ∈ Icc a b, HasDerivAt θ (L*model (p,w)) w) →
        (∀ w ∈ Icc a b, gap β ≤ |model (p,w)|) →
        ‖∫ w in a..b, A i w * wave (θ w)‖ ≤ C/L^N := by
  obtain ⟨r,hr,hr'⟩ := model_inverse (b:=b) ha (gap_pos hb) M
  have hh : Control (Icc a b) (fun (p : disk M) w => r (p.val,w)) :=
    sections isCompact_Icc (disk_compact M) (f:=r)
      (fun _ _ => hr.contDiffAt) (fun p => p.property)
  obtain ⟨B,hB,hrj⟩ := line_jets hh N
  obtain ⟨D,hD,hAj⟩ := line_jets h N
  refine ⟨D*(B*2^N)^N*|b-a|,by positivity,?_⟩
  intro i p hp L hL θ hθ hgap
  obtain ⟨S,hS,haS,hbS,hzero⟩ := hz i
  have hR : ContDiff ℝ ∞ (fun w : ℝ => r (p,w)) :=
    hr.comp (contDiff_const.prodMk contDiff_id)
  have hu := uIcc_of_le hab
  have hh' := arbitrary_nonstationary (L:=L) (θ:=θ) (d:=fun w => model (p,w))
    hS haS hbS hzero hR (hA i) hB hD (le_refl (1:ℝ)) hL.ne'
    (by rwa [hu]) (by rw [hu]; exact fun w hw => hr' p hp w hw (hgap w hw))
    N (by rw [hu]; exact hrj ⟨p,hp⟩)
    (by rw [hu]; simpa using hAj i)
  simpa only [abs_of_pos hL,one_pow,mul_one] using hh'

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
