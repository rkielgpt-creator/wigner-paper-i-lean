module
public import HermiteCross

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Finset Filter
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators
noncomputable section
def reflectScalar {d:ℕ} (q p:Xspace d) (w:Fin d→ℂ) : ℂ :=
  ∏ i, Complex.exp (-(q i:ℂ)^2-(p i:ℂ)^2+2*((q i:ℂ)-I*p i)*w i)
theorem reflect_packet_one (q p x:ℝ) (w:ℂ) :
    conj (Complex.exp (-(I*(2*((x:ℂ)-q))*(p:ℂ)))) * hermitePacket w (2*q-x) =
    Complex.exp (-(q:ℂ)^2-(p:ℂ)^2+2*((q:ℂ)-I*p)*w)*hermitePacket ((q:ℂ)+I*p-w) x := by
  unfold hermitePacket
  rw [←Complex.exp_conj,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  simp [map_ofNat]
  ring_nf
  simp [Complex.I_sq] <;> ring
theorem reflect_arbitrary_packet {d:ℕ} (q p:Xspace d) (w:Fin d→ℂ) :
    phaseReflect q p (packetLp w) = reflectScalar q p w • packetLp (classicalParam q p-w) := by
  apply Lp.ext
  filter_upwards [phaseReflect_ae q p (packetLp w),(reflect_preserving q).quasiMeasurePreserving.ae (packetLp_ae w),
    Lp.coeFn_smul (reflectScalar q p w) (packetLp (classicalParam q p-w)),packetLp_ae (classicalParam q p-w)] with x ha hb hc hd
  rw [ha,hb,hc,Pi.smul_apply,hd,smul_eq_mul]
  unfold packetPhase reflectScalar packetVec packetTensor
  rw [Complex.exp_sum,map_prod,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro i _
  exact reflect_packet_one (q i) (p i) (x i) (w i)
theorem wigner_hermite_packet {d:ℕ} (k:Fin d→ℕ) (q p:Xspace d) (w:Fin d→ℂ) :
    wignerN (physicalHermite k) (packetLp w) q p =
      ((Real.pi:ℂ)⁻¹)^d*conj (reflectScalar q p w)*
      ((Real.sqrt (gramMass d):ℂ)*conj (gammaCoeff (classicalParam q p-w) k)) := by
  rw [wigner_hilbert _ _ _ _ EventuallyEq.rfl EventuallyEq.rfl,reflect_arbitrary_packet,inner_smul_left,coherent_inner_hermite]; ring
#print axioms wigner_hermite_packet
end
end Flandrin