module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import CarrierIndex
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Phase convention in the real-carrier limit

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the real-carrier
calculation in the epigraph rigidity proof (308c60df §2, f00898b5 §4).
W(u,v) is linear in u. For a carrier frequency p and position x use
exp(i p (q-x)), so the limit has no residual oscillation at the center.
-/
noncomputable section
open scoped ComplexConjugate Topology
open Filter Flandrin
namespace Wigner.NegativeCorrection
variable {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Fintype ι]
variable {B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ} {k : ℕ}

/-- The two factors for shifting the frequency modulation to the packet center. -/
def phase (p x : ℝ) := Complex.exp (-Complex.I * p * x)

/-- The positive row scaling in the completed square, unbounded.tex 282-305. -/
def rowScale (σ m : ℝ) : ℝ := Real.exp (m^2/(2*σ^2)) / Real.sqrt σ

theorem rowScale_pos {σ : ℝ} (hs : 0 < σ) (m : ℝ) : 0 < rowScale σ m :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hs)

theorem rowScale_mul {σ : ℝ} (hs : 0 < σ) (m n : ℝ) :
    rowScale σ m * rowScale σ n = σ⁻¹ * Real.exp ((m^2+n^2)/(2*σ^2)) := by
  rw [rowScale, rowScale, div_mul_div_comm, Real.mul_self_sqrt hs.le, ← Real.exp_add,
    ← add_div, div_eq_mul_inv, mul_comm]

/-- Completing the square in the cross Wigner Gaussian. Here u = q − x,
and p is the momentum variable before the contour deformation. -/
theorem gaussian_exponent {σ : ℝ} (hs : 0 < σ) (m n u p : ℝ) :
    let l := (m+n)/2
    let d := (m-n)/2
    ((m:ℂ)^2+n^2)/(2*(σ:ℂ)^2) - (u:ℂ)^2/(σ:ℂ)^2 -
        (σ:ℂ)^2 * (p - (l:ℂ)/(σ:ℂ)^2)^2 +
        Complex.I * (m - (n:ℂ)) * u/(σ:ℂ)^2 =
    -((u:ℂ)-Complex.I*d)^2/(σ:ℂ)^2 + 2*l*(p:ℂ) - (σ:ℂ)^2*(p:ℂ)^2 := by
  dsimp
  push_cast
  have h := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp
  linear_combination ((m:ℂ) - n)^2 * Complex.I_sq

theorem centered_phase (p x q : ℝ) :
    phase p x * Complex.exp (Complex.I * p * q) =
      Complex.exp (Complex.I * p * (q-x)) := by
  rw [phase, ← Complex.exp_add]
  congr 1
  ring

theorem centered_pair (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (u v : E) (p r x : ℝ) :
    B (phase p x • u) (phase r x • v) =
      Complex.exp (-Complex.I * (p-r) * x) * B u v := by
  rw [map_smul B, LinearMap.smul_apply, smul_eq_mul, map_smulₛₗ, smul_eq_mul]
  change phase p x * (conj (phase r x) * B u v) = _
  rw [← mul_assoc, phase, phase, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  rw [← Complex.exp_add]
  congr 2
  ring

/-- Pass the physical index bound to any entrywise limit of rescaled
finite lists. The carrier calculation uses the common factor 1/√π.
This proves the index passage only, independently of the contour integral. -/
theorem IndexLE.carrier_limit (hk : IndexLE B k)
    {α : Type*} {l : Filter α} [l.NeBot] (v : α → ι → E) (d : α → ι → ℝ)
    {r : ℝ} (hr : 0 < r) {A : ι → ι → ℂ}
    (h : ∀ i j, Tendsto (fun t => (d t i : ℂ) * (d t j : ℂ) * B (v t i) (v t j))
      l (𝓝 ((r : ℂ) * A i j))) :
    AtMostNegSquares k A :=
  AtMostNegSquares.of_pos_mul hr
    (AtMostNegSquares.of_tendsto h (Eventually.of_forall fun t => (hk.gram (v t)).diag (d t)))

#print axioms centered_pair
#print axioms IndexLE.carrier_limit
end Wigner.NegativeCorrection
