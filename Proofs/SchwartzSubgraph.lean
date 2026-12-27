module
public import PhysicalFilter
public import WignerCovariance

@[expose] public section

/-!
# The complementary Wigner form on Schwartz waves

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the form in
`2026-12-25-wigner-epigraph-infinite-index-rigidity.md` (308c60df §§1-2),
as used in Paper I, `unbounded.tex`, lines 26-37 and 282-305.
The account5 Schwartz Wigner integrability and parity formulas give
sesquilinearity and Hermitian symmetry directly on the strict subgraph.
We use the first-slot linear convention and angular normalization h = 1.
-/

noncomputable section
open MeasureTheory Wigner.Fock
open scoped ComplexConjugate SchwartzMap

namespace Wigner.NegativeCorrection

def pairing (s : Set ℂ) (u v : 𝓢(ℝ, ℂ)) : ℂ :=
  ∫ z in s, wignerLp 1 (u.toLp 2) (v.toLp 2) z

private theorem pairing_swap (s : Set ℂ) (u v : 𝓢(ℝ, ℂ)) :
    pairing s v u = conj (pairing s u v) := by
  unfold pairing
  simp_rw [wignerLp_swap 1 (u.toLp 2) (v.toLp 2)]
  exact integral_conj

private theorem pairing_add (s : Set ℂ) (u v w : 𝓢(ℝ, ℂ)) :
    pairing s (u + v) w = pairing s u w + pairing s v w := by
  unfold pairing
  rw [← integral_add (plane_wigner_integrable one_pos u w).integrableOn
    (plane_wigner_integrable one_pos v w).integrableOn]
  apply integral_congr_ae
  filter_upwards with z
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_add]
  simp only [SchwartzMap.toLpCLM_apply, wignerLp_inner, inner_add_right, mul_add]

private theorem pairing_smul (s : Set ℂ) (a : ℂ) (u v : 𝓢(ℝ, ℂ)) :
    pairing s (a • u) v = a * pairing s u v := by
  unfold pairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.toLpCLM_apply]
  simp only [wignerLp_inner, inner_smul_right, mul_left_comm]

def regionForm (s : Set ℂ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ⋆[ℂ] ℂ where
  toFun u :=
    { toFun := pairing s u
      map_add' := fun v w => by
        rw [pairing_swap s (v + w) u, pairing_add, map_add,
          pairing_swap s v u, pairing_swap s w u]
      map_smul' := fun a v => by
        rw [pairing_swap s (a • v) u, pairing_smul, map_mul, pairing_swap s v u, smul_eq_mul] }
  map_add' u v := by
    apply LinearMap.ext
    exact fun w => pairing_add s u v w
  map_smul' a u := by
    apply LinearMap.ext
    exact fun v => pairing_smul s a u v

/-- Integrate the cross Wigner transform over the strict subgraph of f. -/
def subgraphForm (f : ℝ → ℝ) : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ⋆[ℂ] ℂ :=
  regionForm {z : ℂ | z.im < f z.re}

theorem subgraphForm_apply (f : ℝ → ℝ) (u v : 𝓢(ℝ, ℂ)) :
    subgraphForm f u v =
      ∫ z in {z : ℂ | z.im < f z.re},
        wignerLp 1 (u.toLp 2 (volume : Measure ℝ)) (v.toLp 2 (volume : Measure ℝ)) z :=
  rfl

theorem subgraphForm_hermitian (f : ℝ → ℝ) (u v : 𝓢(ℝ, ℂ)) :
    subgraphForm f v u = conj (subgraphForm f u v) :=
  pairing_swap _ u v

#print axioms subgraphForm_apply
#print axioms subgraphForm_hermitian
end Wigner.NegativeCorrection
