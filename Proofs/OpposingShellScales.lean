module
public import OpposingShellDyadic

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

def dyadic (i : ℤ) := (2:ℝ)^i

theorem dyadic_pos (i : ℤ) : 0 < dyadic i := by unfold dyadic; positivity

theorem dyadic_injective : Function.Injective dyadic :=
  (show StrictMono dyadic from fun _ _ h => zpow_lt_zpow_right₀ (by norm_num) h).injective

/-- The three coordinates are the base-two exponents of q, η, ρ. -/
abbrev Key (R k : ℝ) :=
  {x : ℤ × ℤ × ℤ // R*dyadic x.1*dyadic x.2.1*dyadic x.2.2 = k}

def pair (p : Key R k) : ℤ × ℤ := (p.val.1,p.val.2.2)

theorem pair_injective (hR : 0 < R) : Function.Injective (pair (R:=R) (k:=k)) := by
  rintro ⟨⟨q,g,r⟩,hx⟩ ⟨⟨q',g',r'⟩,hy⟩ he
  change (q,r) = (q',r') at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hd := mul_right_cancel₀ (dyadic_pos r).ne' (hx.trans hy.symm)
  have hg := mul_left_cancel₀ (mul_pos hR (dyadic_pos q)).ne' hd
  have he : g = g' := dyadic_injective hg
  subst g'
  rfl

abbrev Data (X : Type*) [MeasureSpace X] := Space (volume : Measure X)
abbrev Operator (X : Type*) [MeasureSpace X] := Data X →L[ℂ] Data X

def pl (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :
    Unitary (volume : Measure X) := Lp.fourierTransformₗᵢ X ℂ

def freqOp (m : Symbol X) : Operator X := m.cutoff (pl X)
def posOp (m : Symbol X) : Operator X :=
  m.cutoff (LinearIsometryEquiv.refl ℂ (Data X))

def output (L Q : ℤ → Symbol X) (i : ℤ) := (freqOp (L i)).comp (freqOp (Q i))

theorem output_bessel {Q : ℤ → Symbol X} (L : ℤ → Symbol X)
    {C : ℝ} (hQ : Overlap Q C) :
    Bessel (fun i => adjoint (output L Q i)) C :=
  left_multiplier (hQ.adjoint (pl X)) (fun i => (L i).norm_cutoff (pl X))
    (fun i => (L i).commute (Q i) (pl X))

end Flandrin.OpposingShell
