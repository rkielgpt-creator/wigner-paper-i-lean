module
public import OpposingCompError

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

open ContinuousLinearMap
variable {M a b c d x y C : ℝ} {w u : ℕ} {T : Finset Triple} {A : Blocks}

theorem off_project (x y : ℝ) (i k : ℤ) (f : Data ℝ) :
    freqOp (offBand x y i k) (freqOp (wholeBand (i+k)) f) =
      freqOp (offBand x y i k) f := by
  let m := offBand x y i k
  let h := wholeBand (i+k)
  apply (pl ℝ).injective
  simp only [freqOp,Symbol.apply_cutoff]
  apply Lp.ext
  filter_upwards [m.ae_action (h.action (pl ℝ f)),h.ae_action (pl ℝ f),
    m.ae_action (pl ℝ f)] with ξ ha hb hc
  change m.action (h.action (pl ℝ f)) ξ = m.action (pl ℝ f) ξ
  rw [ha,hb,hc]
  by_cases hh : ξ ∈ wholeSet (i+k)
  · simp [h,wholeBand,hh]
  simp [m,offBand,hh]

theorem off_resolution (x y : ℝ) (i : ℤ) (f : Data ℝ) :
    HasSum (fun k => freqOp (offBand x y i k) f) (f - freqOp (nearBand x y i) f) := by
  let m := nearBand x y i
  have h := whole_resolution i f
  have he (k : ℤ) : freqOp (offBand x y i k) f =
      freqOp (wholeBand (i+k)) f - freqOp m (freqOp (wholeBand (i+k)) f) := by
    let H := wholeBand (i+k)
    let G := offBand x y i k
    apply (pl ℝ).injective
    simp only [map_sub,freqOp,Symbol.apply_cutoff]
    apply Lp.ext
    filter_upwards [G.ae_action (pl ℝ f),H.ae_action (pl ℝ f),
      m.ae_action (H.action (pl ℝ f)),Lp.coeFn_sub (H.action (pl ℝ f))
        (m.action (H.action (pl ℝ f)))] with ξ ha hb hc hd
    change G.action (pl ℝ f) ξ = (H.action (pl ℝ f)-m.action (H.action (pl ℝ f)) : Data ℝ) ξ
    rw [ha,hd,Pi.sub_apply,hc,hb]
    by_cases hh : ξ ∈ wholeSet (i+k) <;> by_cases hj : ξ ∈ nearSet x y i <;>
      simp [G,H,m,offBand,wholeBand,nearBand,hh,hj]
  simp_rw [he]
  exact h.sub (h.mapL (freqOp m))

theorem norm_cut (m : Symbol ℝ) (B : Operator ℝ) :
    ‖(posOp m).comp B‖ ≤ ‖B‖ := by
  refine (opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg _) (m.norm_cutoff _)

theorem cut_back (B : Operator ℝ) (m : Symbol ℝ) :
    ‖B.comp (freqOp m)‖ ≤ ‖B‖ := by
  refine (opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (m.norm_cutoff _)

def applyPair (A : Blocks) (p : Triple) (n : ℕ) (v f : positiveEnergy) :=
  ⟪(v:Data ℝ), A p n (f:Data ℝ)⟫_ℂ

def offOp (M c d x y : ℝ) (k : ℤ) (A : Blocks) : Blocks :=
  fun p n => (posOp (defect M c d p.2.2)).comp ((A p n).comp (freqOp (offBand x y p.1 k)))

def offRate (k : ℤ) := (√(1/2:ℝ))^k.natAbs

theorem sqrt_offRate (k : ℤ) : √(offRate k) = tail k := by
  unfold offRate tail
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by positivity)]

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

