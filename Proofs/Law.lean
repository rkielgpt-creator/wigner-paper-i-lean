module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Flandrin
open MeasureTheory Set
noncomputable section
/-- The signed orientation of a list, with the NEW clock inserted first. Diagonals
are assigned zero. The unit convention is chosen so a single pole has response
1-2 exp(-a t), not its negative. -/
def orient (t u : ℝ) : ℝ := if u < t then 1 else if t < u then -1 else 0
def parity (t : ℝ) (x : List ℝ) : ℝ := (x.map (orient t)).prod
def orientation : List ℝ → ℝ :=
  List.rec (motive := fun _ => ℝ) 1 (fun t x prev => parity t x * prev)
theorem orientation_nil : orientation [] = 1 := rfl
theorem orientation_cons (t : ℝ) (x : List ℝ) :
    orientation (t :: x) = parity t x * orientation x := rfl
/-- Literal iterated integrals of independent real exponential clock densities on Ioi 0,
not an abstract expectation axiom. -/
def clockAvg (a : ℝ) (f : ℝ → ℝ) : ℝ := ∫ t : ℝ in Ioi 0, a * Real.exp (-(a*t)) * f t
def clocks : List ℝ → (List ℝ → ℝ) → ℝ :=
  List.rec (motive := fun _ => (List ℝ → ℝ) → ℝ)
    (fun F => F []) (fun a _ prev F => clockAvg a fun t => prev fun x => F (t :: x))
theorem clocks_nil (F : List ℝ → ℝ) : clocks [] F = F [] := rfl
theorem clocks_cons (a : ℝ) (l : List ℝ) (F : List ℝ → ℝ) :
    clocks (a :: l) F = clockAvg a (fun t => clocks l fun x => F (t :: x)) := rfl
def signedNormalizer (a : List ℝ) : ℝ := clocks a orientation
def response (a : List ℝ) (t : ℝ) : ℝ :=
  clocks a (fun x => parity t x * orientation x) / signedNormalizer a
/-- Inserting a new independently sampled clock computes the Laplace transform of
the normalized parity statistic. This is an unconditional exact identity even
for repeated rates (where a signed normalizer can vanish and Lean uses 0⁻¹=0).
To identify an actual all-pass product one must separately compute the normalizers
for distinct positive rates, and then take limits for repeated poles. -/
theorem laplace_clock_response (s : ℝ) (a : List ℝ) :
    s * (∫ t : ℝ in Ioi 0, Real.exp (-(s*t)) * response a t) =
    signedNormalizer (s :: a) / signedNormalizer a := by
  change s * (∫ t : ℝ in Ioi 0, Real.exp (-(s*t)) *
    (clocks a (fun x => parity t x * orientation x) / signedNormalizer a)) =
    (∫ t : ℝ in Ioi 0, s * Real.exp (-(s*t)) *
    clocks a (fun x => parity t x * orientation x)) / signedNormalizer a
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_div]
  apply integral_congr_ae
  filter_upwards with t
  ring
#print axioms laplace_clock_response
end
end Flandrin
