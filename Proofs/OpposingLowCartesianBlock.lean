module
public import OpposingLowHarmonicBasis

@[expose] public section

/-! Reconstruction on all of Cartesian L², at a fixed triple of scales.
The operator acts on each angular eigenspace with an unconditionally
convergent orthogonal sum on every input. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell
open OpposingCutoff.Small (Four)
open scoped InnerProductSpace

variable {a b K C : ℝ} {s : Params} {A : Params → ℕ → Operator ℝ}

def radialCoeff (x : Data Four) (i : HarmonicLabel) : Data ℝ :=
  (modeCoeff harmonicCopy x i : positiveEnergy).val

structure CartesianBlock (P : ℕ → Operator ℝ) (T : Operator Four) : Prop where
  expansion : ∀ x, HasSum (fun i : HarmonicLabel =>
    cartesianLift (harmonicVector i) (P (i.1+1) (radialCoeff x i))) (T x)
  action : ∀ (l : ℕ) (g : TubeAngularL2) (f : Data ℝ),
    T (cartesianLift (angularZonalProj l g) f) =
      cartesianLift (angularZonalProj l g) (P (l+1) f)

theorem CartesianBlock.unique {P : ℕ → Operator ℝ} {S T : Operator Four}
    (hS : CartesianBlock P S) (hT : CartesianBlock P T) : S = T := by
  ext x : 1
  exact (hS.expansion x).unique (hT.expansion x)

theorem CartesianBlock.orthogonal_zero {P : ℕ → Operator ℝ} {T : Operator Four}
    (hT : CartesianBlock P T) (x : Data Four)
    (hx : ∀ l g f, ⟪x,cartesianLift (angularZonalProj l g) f⟫_ℂ = 0) :
    T x = 0 := by
  have hz (i : HarmonicLabel) : modeCoeff harmonicCopy x i = 0 := by
    apply ext_inner_right ℂ
    intro y
    rw [modeCoeff,ContinuousLinearMap.adjoint_inner_left,inner_zero_left]
    have h := hx i.1 (harmonicVector i) y
    rwa [harmonicVector_fixed] at h
  have hv (i : HarmonicLabel) : radialCoeff x i = 0 := by
    rw [radialCoeff,hz]; rfl
  have ht := hT.expansion x
  simp only [hv,map_zero] at ht
  exact ht.unique hasSum_zero

theorem EnergyBlocks.positive_input (h : EnergyBlocks a b K C A)
    (hs : LargeDetuning K s) (n : ℕ) (f : Data ℝ) :
    A s n (energyCut f) = A s n f := by
  have hS : 0 < inputScale s := by
    have := hs.R
    have := hs.q
    have := hs.rho
    unfold inputScale
    positivity
  have he (x : Data ℝ) : A s n (posOp (energyWindow a b (inputScale s)) x) = A s n x :=
    congrArg (fun T : Operator ℝ => T x) (h.input _ hs n)
  rw [← he (energyCut f),energyWindow_cut h.positive hS,he]

theorem EnergyBlocks.cartesian (h : EnergyBlocks a b K C A) (hs : LargeDetuning K s) :
    ∃ T : Operator Four, ‖T‖ ≤ C*(s.rho/s.eta)*(8*√(s.eta/s.q)) ∧ CartesianBlock (A s) T := by
  let D (i : HarmonicLabel) := positiveOp (A s (i.1+1))
  have hb (i : HarmonicLabel) : ‖D i‖ ≤ C*(s.rho/s.eta)*(8*√(s.eta/s.q)) :=
    (positiveOp_norm _).trans (h.ratio_bound hs _)
  have hc := (norm_nonneg _).trans (h.ratio_bound hs 1)
  obtain ⟨T,hT,hlim,hact⟩ := modeCoeff_diagonal harmonicCopy_orthogonal hc hb
  refine ⟨T,hT,?_,?_⟩
  · intro x
    have he (i : HarmonicLabel) : harmonicCopy i (D i (modeCoeff harmonicCopy x i)) =
        cartesianLift (harmonicVector i) (A s (i.1+1) (radialCoeff x i)) :=
      radialIsometry_positiveOp _ _ _ _
    simpa only [he] using hlim x
  · intro l g f
    refine harmonicSpace_action T l f (A s (l+1) f) ?_ g
    intro i
    let k : HarmonicLabel := ⟨l,i⟩
    have he := hact k (energyCut f)
    change T (cartesianLift (harmonicVector k) (energyCut f)) =
      radialIsometry (harmonicVector k) (harmonicVector_orthonormal.norm_eq_one k)
        (positiveOp (A s (l+1)) (energyCut f)) at he
    rwa [cartesianLift_cut,radialIsometry_positiveOp,h.positive_input hs] at he

theorem EnergyBlocks.cartesian_family (h : EnergyBlocks a b K C A) :
    ∃ T : Params → Operator Four, ∀ s, LargeDetuning K s → CartesianBlock (A s) (T s) := by
  classical
  have he (s : Params) : ∃ T, LargeDetuning K s → CartesianBlock (A s) T := by
    by_cases hs : LargeDetuning K s
    · obtain ⟨T,_,hT⟩ := h.cartesian hs
      exact ⟨T,fun _ => hT⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  exact Classical.axiomOfChoice he

end Flandrin.OpposingTemporal.Stationary.Low
