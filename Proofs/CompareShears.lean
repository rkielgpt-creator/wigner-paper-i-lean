module
public import CompareModes
public import SupplementGraphShearMatrix

@[expose] public section

/-! Explicit opposing-shear Cayley curves with physical frequency
conversion by the factor 2π. -/
noncomputable section
namespace Flandrin.Graph
open Filter Matrix Metric Set MeasureTheory Wigner.SupplementPV InverseCutoff
open WignerPaperISteinStreet NormedSpace
open scoped Topology Matrix.Norms.Operator Real

theorem shearAxis_gram (d : ℕ) (e : ℝ) : shearAxis d e = (2*π) • shearGram d e := by
  rw [← modeRepeat_P]
  simp [shearAxis,shearPencil,paperB,modeRepeat,P,b]

theorem mode_cayley (d : ℕ) (W : M) (F : ℝ → M)
    (hf : ∀ t : ℝ, (1 - t • (WignerPaperISteinStreet.J * W)) * F t =
      1 + t • (WignerPaperISteinStreet.J * W)) :
    let H := (2*π) • modeRepeat d W
    ∀ᶠ x in 𝓝 (0:ℝ), coeffC H H x 0 = modeRepeat d (F (2*π*x)) := by
  intro H
  have ht : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  filter_upwards [ht.eventually (physical_regular H H)] with x hx
  have he := congrArg (modeRepeat d) (hf (2*π*x))
  rw [modeRepeat_mul,modeRepeat_sub,modeRepeat_add,modeRepeat_one,modeRepeat_smul,
    modeRepeat_mul,modeRepeat_J] at he
  have hw : paperJ d * mix H H x 0 = (2*π*x) • (paperJ d * modeRepeat d W) := by
    simp [mix,H,smul_smul,mul_comm x (2*π)]
  rw [← hw] at he
  unfold coeffC cayley
  rw [← he,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hx,Matrix.one_mul]

theorem mode_cx (d : ℕ) (e : ℝ) :
    ∀ᶠ x in 𝓝 (0:ℝ), coeffC (shearAxis d e) (shearAxis d e) x 0 =
      modeRepeat d (cx e (2*π*x)) := by
  simpa only [shearAxis_gram,modeRepeat_P] using mode_cayley d (P e) (cx e) (cx_cayley_left e)

theorem mode_cy (d : ℕ) (e : ℝ) :
    ∀ᶠ y in 𝓝 (0:ℝ), coeffC (shearAxis d (-e)) (shearAxis d (-e)) y 0 =
      modeRepeat d (cy e (2*π*y)) := by
  simpa only [shearAxis_gram,modeRepeat_Q] using mode_cayley d (Q e) (cy e) (cy_cayley_left e)

theorem log_square (d : ℕ) :
    ∀ᶠ S in 𝓝 (1:Mat d), exp ((1/2:ℝ) • localLog (S*S)) = S := by
  have hl : Tendsto (@localLog d) (𝓝 1) (𝓝 0) := by
    rw [← localLog_one d]
    exact (localLog_diff d).continuousAt
  have ht : Tendsto (fun S : Mat d => localLog S + localLog S) (𝓝 1) (𝓝 0) := by
    simpa only [add_zero] using! hl.add hl
  filter_upwards [exp_localLog d,ht.eventually (localLog_exp d)] with S hs hh
  change localLog (exp (localLog S + localLog S)) = _ at hh
  rw [Matrix.exp_add_of_commute _ _ (Commute.refl _),hs] at hh
  rw [hh,← two_smul ℝ,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,hs]

theorem mode_half (d : ℕ) (e : ℝ) :
    ∀ᶠ y in 𝓝 (0:ℝ), halfCayley (shearAxis d (-e)) y = modeRepeat d (half e (2*π*y)) := by
  have ht : Tendsto (fun y : ℝ => modeRepeat d (half e (2*π*y))) (𝓝 0) (𝓝 1) := by
    have hu : Continuous (fun y : ℝ => half e (2*π*y)) :=
      (continuous_iff_continuousAt.mpr fun y => (half_deriv e y).continuousAt).comp
        (continuous_const.mul continuous_id)
    simpa [Function.comp_def,half,h0,h1,den,modeRepeat_one] using
      ((modeRepeat_cont d).comp hu).tendsto 0
  filter_upwards [mode_cy d e,ht.eventually (log_square d)] with y hy hh
  rw [halfCayley,hy,← WignerPaperISteinStreet.half_square,modeRepeat_mul]
  exact hh

theorem mode_comparison (d : ℕ) (e : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ × ℝ),
      comparisonC (shearAxis d e) (shearAxis d (-e)) z.1 z.2 =
      modeRepeat d (symmetric e (2*π*z.1) (2*π*z.2)) := by
  have hx : Tendsto Prod.fst (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_fst.tendsto 0
  have hy : Tendsto Prod.snd (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_snd.tendsto 0
  filter_upwards [hx.eventually (mode_cx d e),hy.eventually (mode_half d e)] with z hp hq
  rw [comparisonC,hq,symmetric,modeRepeat_mul,modeRepeat_mul,← hp]
  simp [coeffC,mix]

#print axioms mode_comparison
#print axioms mode_half
#print axioms shearAxis_gram
end Flandrin.Graph
