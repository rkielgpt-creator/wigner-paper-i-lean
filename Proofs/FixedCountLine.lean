module
public import FixedCountThird
public import FixedCountSampleScale

@[expose] public section

/-! # Third-derivative bound for a line in the actual box integral -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator
open scoped Matrix

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
def fullPhase (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ)
    (θ y : ι → ℝ) : ℝ := θ ⬝ᵥ y + phase T energy b y

omit [DecidableEq ι] in
theorem fullPhase_continuous (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ)
    (θ : ι → ℝ) : Continuous (fullPhase T energy b θ) := by
  unfold fullPhase phase rescaledCubic rowArg phi
  fun_prop

theorem linear_shift (θ y : ι → ℝ) (j : ι) (x : ℝ) :
    θ ⬝ᵥ coordShift j y x = θ ⬝ᵥ y + θ j * x :=
  rowArg_coordShift (fun _ : Unit => θ) y j x ()

theorem fullPhase_jet (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ)
    (θ y : ι → ℝ) (j : ι) :
    ∃ f₁ f₂ : ℝ → ℝ, ScalarJet3
      (fun x => fullPhase T energy b θ (coordShift j y x)) f₁ f₂
      (fun x => phaseThird T energy b j (coordShift j y x)) := by
  have hL : ScalarJet3 (fun x => θ ⬝ᵥ y + θ j*x)
      (fun _ => θ j) (fun _ => 0) (fun _ => 0) :=
    ⟨affine_hasDerivAt _ _,fun x => hasDerivAt_const x _,fun x => hasDerivAt_const x _⟩
  have hP := polynomialJet (cubicLinePoly T j y)
  have hO : ScalarJet3
      (fun x => ∑ i, energy i*phi (rowArg b y i+b i j*x))
      (fun x => ∑ i,(energy i*b i j)*phi1 (rowArg b y i+b i j*x))
      (fun x => ∑ i,(energy i*(b i j)^2)*phi2 (rowArg b y i+b i j*x))
      (fun x => ∑ i,(energy i*(b i j)^3)*phi3 (rowArg b y i+b i j*x)) :=
    ScalarJet3.sum fun i => weightedPhiJet (energy i) (rowArg b y i) (b i j)
  have he := hL.add (hP.add hO)
  simp only [cubicLinePoly_eval,cubicLineThird,zero_add] at he
  simp only [fullPhase,phase,linear_shift,phaseThird_formula,rowArg_coordShift]
  exact ⟨_,_,he⟩

variable {m : ℕ}

theorem shifted_slice (j : Fin (m+1)) (w : Vec m) (x : ℝ) :
    coordShift j (slice j 0 w) x = slice j x w := by
  rw [← slice_update j 0 x]
  funext i
  by_cases h : i = j
  · simp [h,coordShift,slice_self,delta]
  · simp [coordShift,delta,h,Function.update_of_ne]

theorem slice_continuous (j : Fin (m+1)) (w : Vec m) :
    Continuous (fun x => slice j x w) := by
  rw [show (fun x => slice j x w) = (fun x => coordShift j (slice j 0 w) x) from
    (funext (shifted_slice j w)).symm]
  unfold coordShift
  fun_prop

theorem oscillatory_slice (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (energy : ρ → ℝ) (b : ρ → Vec (m+1)) (θ : Vec (m+1))
    (j : Fin (m+1)) (w : Vec m) {l u L : ℝ}
    (hl : l ≤ u) (hL : 0 < L)
    (h : ∀ x ∈ Icc l u, L^3 ≤ |phaseThird T energy b j (slice j x w)|) :
    ‖∫ x in l..u, wave (fun t => fullPhase T energy b θ (slice j t w)) x‖ ≤ 22/L := by
  obtain ⟨f₁,f₂,hj⟩ := fullPhase_jet T energy b θ (slice j 0 w) j
  simp_rw [shifted_slice] at hj
  exact third_bound hl hL hj.h1 hj.h2 hj.h3 h

omit [DecidableEq ι] in
def amplitude (b : ρ → ι → ℝ) (y : ι → ℝ) : ℝ :=
  Real.exp (-damping b y/2) / ∏ i, y i

omit [DecidableEq ι] in
theorem scalar_factor (T : ι → ι → ι → ℝ) (energy : ρ → ℝ) (b : ρ → ι → ℝ)
    (θ y : ι → ℝ) :
    scalar (rescaledCubic T) b energy θ y =
      (amplitude b y:ℂ) * Complex.exp (↑(fullPhase T energy b θ y) * Complex.I) := by
  rw [scalar, fullPhase, amplitude, Complex.ofReal_div (Real.exp _),Complex.ofReal_exp,Complex.ofReal_add,
    Complex.exp_add,add_mul,Complex.exp_add]
  change _ * (Complex.exp ↑(-damping b y / 2) *
    Complex.exp (↑(phase T energy b y)*Complex.I)) / _ = _
  ring

#print axioms oscillatory_slice
#print axioms scalar_factor
end Flandrin.FixedCount.Oscillation
