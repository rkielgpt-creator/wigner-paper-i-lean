module
public import SupplementGraphSymbol

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

def cayley (L : Mat d) := (1 - paperJ d * L)⁻¹ * (1 + paperJ d * L)
def body (P L : Mat d) := -((1 - paperJ d * L)⁻¹)ᵀ * P * (1 - paperJ d * L)⁻¹

def push (T G : Mat d) := (T⁻¹)ᵀ * G * T⁻¹

def mix (P Q : Mat d) (x y : ℝ) := x • P + y • Q
def coeffG (P Q : Mat d) (x y : ℝ) := body P (mix P Q x y)
def coeffC (P Q : Mat d) (x y : ℝ) := cayley (mix P Q x y)
def coeffH (P Q : Mat d) (x y h k : ℝ) :=
  let G := fun u => coeffG P Q u y
  let C := fun u => coeffC P Q u y
  let T₁ := (C (x+h))⁻¹ * C x
  let T₂ := T₁ * (C (x+k))⁻¹ * C (x+k+h)
  (-G (x+h)) + push T₁ (G x - G (x+k)) + push T₂ (G (x+k+h))

end Flandrin.Graph
