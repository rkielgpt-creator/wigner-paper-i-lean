module
public import HalfplaneCarrierIndex
public import HalfplaneNormalization

@[expose] public section

/-! Reflection of the physical carrier and its negative-square bound. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Set Complex Flandrin
open scoped Topology ComplexConjugate

/-- Only the sample size used by the already verified amplification
theorem is needed; the actual physical index gives this directly. -/
def CarrierAmplificationIndex (F:ℂ→ℂ)(k:ℕ):Prop:=
  ∀ (x:ℝ)(pts:Fin (k+1)⊕Fin (k+1)→ℂ), (∀ i,0<(pts i).re)→
    AtMostNegSquares k (fun i j=>normalizedCarrier F x (pts i) (pts j))

theorem carrier_amplification_index_of_physical {F:ℂ→ℂ}{k:ℕ}
    (hF:Differentiable ℂ F)(hr:∀ t:ℝ,(F t).im=0)
    (hk:IndexLE (subgraphForm (fun q:ℝ=>(F q).re)) k):
    CarrierAmplificationIndex F k:=
  fun x pts hp=>normalizedCarrier_index hF hr hk x pts hp

/-- Conjugation preserves the finite negative-square bound. This
makes the reflected-tail kernel identity a literal congruence
argument, rather than adding a symmetry premise. -/
theorem carrier_gram_congr_conj {ι κ:Type*}[Fintype ι]
    (A:ι→ι→ℂ)(C:κ→ι→ℂ):
    gramCongr (fun i j=>conj (A i j)) C=
      (fun a b=>conj (gramCongr A (fun r j=>conj (C r j)) a b)):=by
  ext a b
  unfold gramCongr
  simp only [map_sum,map_mul,Complex.conj_conj]

theorem carrier_gram_eval_conj {ι:Type*}[Fintype ι](A:ι→ι→ℂ)(u:ι→ℂ):
    gramEval (fun i j=>conj (A i j)) u=gramEval A (fun i=>conj (u i)):=by
  have h:(∑ i,∑ j,u i*conj (u j)*conj (A i j))=
      conj (∑ i,∑ j,conj (u i)*conj (conj (u j))*A i j):=by
    simp only [map_sum,map_mul,Complex.conj_conj]
  unfold gramEval
  rw [h,Complex.conj_re]

theorem carrier_index_conj {ι:Type*}[Fintype ι]{A:ι→ι→ℂ}{k:ℕ}
    (h:AtMostNegSquares k A):AtMostNegSquares k (fun i j=>conj (A i j)):=by
  intro C hC
  apply h (fun i j=>conj (C i j))
  intro u hu
  have hConju:(fun i=>conj (u i))≠0:=by
    intro h0
    apply hu
    funext i
    have he:=congrFun h0 i
    have he':conj (conj (u i))=conj (0:ℂ):=congrArg conj he
    simpa using he'
  have hneg:=hC _ hConju
  rw [carrier_gram_congr_conj,carrier_gram_eval_conj] at hneg
  simpa only [Complex.conj_conj] using hneg

def carrierReflect (F:ℂ→ℂ)(z:ℂ):ℂ:=F (-z)

theorem carrier_polar_reflect (F:ℂ→ℂ)(x:ℝ)(z w:ℂ):
    carrierPolar (carrierReflect F) x z (conj w)=
      carrierPolar F (-x) (conj w) z:=by
  unfold carrierPolar carrierReflect
  have hArg:-((x:ℂ)+((z-conj w)/2)*I)=((-x:ℝ):ℂ)+((conj w-z)/2)*I:=by
    push_cast;ring
  rw [hArg,add_comm z (conj w)]

theorem carrier_normalized_reflect (F:ℂ→ℂ)(x:ℝ)(z w:ℂ):
    normalizedCarrier (carrierReflect F) x z w=
      normalizedCarrier F (-x) (conj w) (conj z):=by
  unfold normalizedCarrier
  simp only [carrier_polar_reflect,Complex.conj_conj]
  rw [mul_comm]

theorem carrier_amplification_index_reflect {F:ℂ→ℂ}{k:ℕ}
    (hF:Differentiable ℂ F)(hr:∀t:ℝ,(F t).im=0)
    (hK:CarrierAmplificationIndex F k):CarrierAmplificationIndex (carrierReflect F) k:=by
  intro x pts hp
  have hh:=hK (-x) (fun i=>conj (pts i)) (fun i=>by simpa using hp i)
  have hConj:=carrier_index_conj hh
  have hE : (fun i j=>normalizedCarrier (carrierReflect F) x (pts i) (pts j))=
      (fun i j=>conj (normalizedCarrier F (-x) (conj (pts i)) (conj (pts j)))):=by
    funext i j
    rw [carrier_normalized_reflect,normalizedCarrier_swap hF hr]
  rw [hE]
  exact hConj

#print axioms carrier_amplification_index_of_physical
#print axioms carrier_amplification_index_reflect
end Wigner.NegativeCorrection
