module
public import HermitePosition
public import WignerWeights
public import ProbeSchwartz

@[expose] public section

/-!
# Schwartz representatives of the physical Hermite basis

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team for the bounded planar
team's Plancherel argument in setup.tex 13-18 and walk.tex 52-56 at d453a6b7.
We start with the formal team's Gaussian Schwartz packet (ProbeSchwartz and
ProbeSchwartzDecay). Account 5's HermitePosition and WignerWeights supply
the position recurrence and multiplication by the coordinate on Schwartz
space. We use their normalization in HermiteTransform and HermiteOrthonormal.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real
open scoped SchwartzMap

/-- Solve the position recurrence for the next Hermite function, starting
with the normalized Gaussian. The lower term has zero coefficient at zero. -/
private theorem hermite_schwartz_pointwise {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ x, f x = hermite h n x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨(√(√(π*h)) : ℂ)⁻¹ • Flandrin.packetSchwartz (1/(2*h)) (by positivity) 0 0, ?_⟩
      intro x
      rw [smul_apply, smul_eq_mul, hermite_zero_eq]
      congr 1
      change Flandrin.packetGaussian _ 0 0 x = _
      unfold Flandrin.packetGaussian
      congr 1
      push_cast
      ring
    | succ n =>
      obtain ⟨f, hf⟩ := ih n (by omega)
      obtain ⟨g, hg⟩ := ih (n-1) (by omega)
      have ha : (√(h*((n:ℝ)+1)/2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      refine ⟨(√(h*((n:ℝ)+1)/2) : ℂ)⁻¹ •
        (timesPosition f - (√(h*n/2) : ℂ) • g), ?_⟩
      intro x
      rw [smul_apply, smul_eq_mul, sub_apply, timesPosition_apply, smul_apply, smul_eq_mul,
        hf, hg, hermite_position hh, add_sub_cancel_right, inv_mul_cancel_left₀ ha]

/-- Every physical Hermite basis vector is the L² class of a Schwartz function. -/
theorem hermite_schwartz {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∃ f : 𝓢(ℝ, ℂ), f.toLp 2 (volume : Measure ℝ) = hermiteLp hh n := by
  obtain ⟨f, hf⟩ := hermite_schwartz_pointwise hh n
  refine ⟨f, Lp.ext ?_⟩
  refine (f.coeFn_toLp (p := 2) (by norm_num) volume).trans ?_
  rw [funext hf]
  exact (hermite_memLp hh n).coeFn_toLp.symm

#print axioms hermite_schwartz
end Wigner.Walk
