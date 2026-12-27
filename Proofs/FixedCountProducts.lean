module
public import FixedCountPhysical

@[expose] public section

/-! Factorization of the full cross-Wigner distribution into the
oscillator and flat blocks of the normal form. -/

noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Filter Complex Matrix
open scoped ComplexConjugate
variable {d n : ℕ}

/-- Split the first d and last n coordinates, preserving Lebesgue measure. -/
def splitVec (d n : ℕ) : Vec (d+n) ≃ᵐ Vec d × Vec n :=
  (MeasurableEquiv.arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin n => ℝ))

theorem splitVec_volume (d n : ℕ) : MeasurePreserving (splitVec d n) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin n => ℝ)).comp
    (volume_preserving_arrowCongr' finSumFinEquiv.symm (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume))

theorem splitVec_first (q : Vec (d+n)) (i : Fin d) :
    (splitVec d n q).1 i = q (Fin.castAdd n i) := rfl

theorem splitVec_last (q : Vec (d+n)) (i : Fin n) :
    (splitVec d n q).2 i = q (Fin.natAdd d i) := rfl

def blockWave (f : Vec d → ℂ) (u : Vec n → ℂ) (x : Vec (d+n)) :=
  f (splitVec d n x).1 * u (splitVec d n x).2

private def integrand (f g : Vec d → ℂ) (q p x : Vec d) :=
  exp (∑ i, -(I*(x i)*(p i))) * f (fun i => q i + x i/2) * conj (g (fun i => q i - x i/2))

private theorem integrand_split (f g : Vec d → ℂ) (u v : Vec n → ℂ) (q p x : Vec (d+n)) :
    integrand (blockWave f u) (blockWave g v) q p x =
      integrand f g (splitVec d n q).1 (splitVec d n p).1 (splitVec d n x).1 *
      integrand u v (splitVec d n q).2 (splitVec d n p).2 (splitVec d n x).2 := by
  unfold integrand blockWave
  rw [Fin.sum_univ_add,exp_add,map_mul]
  change _ = exp (∑ i : Fin d, -(I*(x (Fin.castAdd n i))*(p (Fin.castAdd n i)))) *
      f (fun i => q (Fin.castAdd n i) + x (Fin.castAdd n i)/2) *
      conj (g (fun i => q (Fin.castAdd n i) - x (Fin.castAdd n i)/2)) *
      (exp (∑ i : Fin n, -(I*(x (Fin.natAdd d i))*(p (Fin.natAdd d i)))) *
        u (fun i => q (Fin.natAdd d i) + x (Fin.natAdd d i)/2) *
        conj (v (fun i => q (Fin.natAdd d i) - x (Fin.natAdd d i)/2)))
  ac_rfl

/-- Exact factorization with the original multidimensional normalization. -/
theorem wignerN_blocks (f g : Vec d → ℂ) (u v : Vec n → ℂ) (q p : Vec (d+n)) :
    wignerN (blockWave f u) (blockWave g v) q p =
      wignerN f g (splitVec d n q).1 (splitVec d n p).1 *
      wignerN u v (splitVec d n q).2 (splitVec d n p).2 := by
  let F := integrand f g (splitVec d n q).1 (splitVec d n p).1
  let G := integrand u v (splitVec d n q).2 (splitVec d n p).2
  let c := 1/(2*(Real.pi:ℂ))
  change c^(d+n) * (∫ x, integrand (blockWave f u) (blockWave g v) q p x) =
    c^d * (∫ x, F x) * (c^n * ∫ x, G x)
  have he : (∫ x, integrand (blockWave f u) (blockWave g v) q p x) =
      (∫ x, F x) * ∫ x, G x := by
    refine Eq.trans ?_ (integral_prod_mul F G)
    rw [← Measure.volume_eq_prod, ← (splitVec_volume d n).integral_comp']
    exact integral_congr_ae (Eventually.of_forall (integrand_split f g u v q p))
  rw [he,pow_add]
  ring

#print axioms splitVec_volume
#print axioms wignerN_blocks
end Flandrin.FixedCount
