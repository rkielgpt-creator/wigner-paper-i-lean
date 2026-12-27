module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate
noncomputable section
/-- Actual angular-frequency sesquilinear cross-Wigner transform, in dimension one. -/
def wigner1 (f g : ℝ → ℂ) (q p : ℝ) : ℂ := (1/(2*(Real.pi:ℂ)))*
  ∫ u : ℝ, Complex.exp (-(I*u*p))*f (q+u/2)*conj (g (q-u/2))
/-- Hermite generating packets for the physicists' convention. Coefficient of
z^k equals exp(-q²/2) H_k(q)/k!; no normalized-basis theorem is assumed here. -/
def hermitePacket (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-(x:ℂ)^2/2+2*z*x-z^2)
/-- Exact formula for the true cross-Wigner integral of two arbitrary complex
Gaussian generating packets. The angular factors yielding diagonality are explicit.
Not an assertion of spectral completeness or of general symplectic covariance. -/
theorem wigner1_packets (z w : ℂ) (q p : ℝ) :
    wigner1 (hermitePacket z) (hermitePacket w) q p =
      (1/(2*(Real.pi:ℂ))) * (((Real.pi:ℂ) / -(-(1/4:ℂ))) ^ (1/2:ℂ)) *
      Complex.exp (-(q:ℂ)^2-(p:ℂ)^2+2*((q:ℂ)-I*p)*z+2*((q:ℂ)+I*p)*conj w-2*z*(conj w)) := by
  let c : ℂ := z-conj w-I*p
  let d : ℂ := -(q:ℂ)^2+2*(z+conj w)*q-z^2-(conj w)^2
  have hf (u : ℝ) : Complex.exp (-(I*u*p))*hermitePacket z (q+u/2)*conj (hermitePacket w (q-u/2)) =
      Complex.exp ((-(1/4:ℂ)) * (u:ℂ)^2+c*u+d) := by
    have hc (v : ℝ) : conj (hermitePacket w v) = hermitePacket (conj w) v := by
      have htwo : conj (2:ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
      simp [hermitePacket,←Complex.exp_conj,htwo]
    rw [hc]; unfold hermitePacket
    push_cast
    rw [← Complex.exp_add,← Complex.exp_add]
    congr 1
    dsimp [c,d]
    ring
  unfold wigner1
  simp_rw [hf]
  rw [integral_cexp_quadratic (by norm_num : (-(1/4:ℂ)).re<0) c d,←mul_assoc]
  congr 2
  dsimp [d,c]
  ring_nf
  simp [Complex.I_sq] <;> ring
#print axioms wigner1_packets
end
end Flandrin
