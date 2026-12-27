module
public import FixedPacketGaussianBaseDot
public import FixedPacketTensorDot
public import FixedPacketDensityDot
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section
namespace WignerPaperIFixedPacket
open scoped SchwartzMap ComplexConjugate
open MeasureTheory Filter Set Real Complex
open scoped ContDiff Topology BigOperators RealInnerProductSpace

/-- Exactly the normalized one-dimensional generating packet used in (1.6). -/
def normalizedPacketOne (u : ℂ) : 𝓢(ℝ,ℂ) :=
  ((Real.pi ^ (-(1/4 : ℝ)) : ℝ) : ℂ) •
    packetSchwartz (1/2) (by positivity) ((Real.sqrt 2:ℂ)*u) (-(u^2)/2)

theorem normalizedPacketOne_apply (u : ℂ) (x : ℝ) :
    normalizedPacketOne u x = ((Real.pi ^ (-(1/4:ℝ)):ℝ):ℂ) *
      Complex.exp (-(x:ℂ)^2/2 + (Real.sqrt 2:ℂ)*u*x - u^2/2) := by
  change _ * packetGaussian _ _ _ x = _
  unfold packetGaussian
  congr 2
  push_cast
  ring

theorem normalizedPacketOne_ne_zero (u : ℂ) (x : ℝ) :
    normalizedPacketOne u x ≠ 0 := by
  rw [normalizedPacketOne_apply]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos Real.pi_pos _).ne')
    (Complex.exp_ne_zero _)

/-- Actual finite product of smooth, rapidly decreasing maps. The dimension
zero case is included as the constant on a one-point vector space. -/
def finHeadEquiv (d : ℕ) : (Fin (d+1)→ℝ) ≃L[ℝ] (ℝ × (Fin d→ℝ)) :=
  ({ toFun := fun x => (x 0, fun i => x i.succ)
     invFun := fun p => Fin.cons p.1 p.2
     left_inv := by intro x; funext i; exact Fin.cases (by simp) (fun j => by simp) i
     right_inv := by intro p; ext <;> simp
     map_add' := by intro x y; rfl
     map_smul' := by intro c x; rfl } :
      (Fin (d+1)→ℝ) ≃ₗ[ℝ] (ℝ × (Fin d→ℝ))).toContinuousLinearEquiv

theorem finHeadEquiv_apply (d : ℕ) (x : Fin (d+1)→ℝ) :
    finHeadEquiv d x = (x 0, fun i=>x i.succ) := rfl

def emptyTensor : 𝓢(Fin 0→ℝ,ℂ) :=
  (show HasCompactSupport (fun _ : Fin 0→ℝ => (1:ℂ)) from
    isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)).toSchwartzMap contDiff_const

def tensorPi : (d : ℕ) → (Fin d → 𝓢(ℝ,ℂ)) → 𝓢(Fin d→ℝ,ℂ) :=
  Nat.rec (motive := fun d => (Fin d → 𝓢(ℝ,ℂ)) → 𝓢(Fin d→ℝ,ℂ))
    (fun _ => emptyTensor)
    (fun d recF f => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finHeadEquiv d)
      (tensorSchwartz (f 0) (recF (fun j => f j.succ))))

theorem tensorPi_apply (d : ℕ) (f : Fin d→𝓢(ℝ,ℂ)) (x : Fin d→ℝ) :
    tensorPi d f x = ∏ i, f i (x i) := by
  induction d with
  | zero => change 1=∏i:Fin 0, f i (x i); simp
  | succ d ih =>
    change SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (finHeadEquiv d)
      (tensorSchwartz (f 0) (tensorPi d (fun j => f j.succ))) x = _
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      tensorSchwartz_apply, finHeadEquiv_apply, Fin.prod_univ_succ, ih]

def normalizedPacket (d : ℕ) (u : Fin d→ℂ) : 𝓢(Fin d→ℝ,ℂ) :=
  tensorPi d (fun i => normalizedPacketOne (u i))

theorem normalizedPacket_apply (d : ℕ) (u : Fin d→ℂ) (x : Fin d→ℝ) :
    normalizedPacket d u x = ∏ i, ((Real.pi ^ (-(1/4:ℝ)):ℝ):ℂ) *
      Complex.exp (-(x i:ℂ)^2/2 + (Real.sqrt 2:ℂ)*(u i)*(x i) - (u i)^2/2) := by
  simp only [normalizedPacket, tensorPi_apply, normalizedPacketOne_apply]

theorem normalizedPacket_ne_zero (d : ℕ) (u : Fin d→ℂ) (x : Fin d→ℝ) :
    normalizedPacket d u x ≠ 0 := by
  rw [normalizedPacket, tensorPi_apply]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => normalizedPacketOne_ne_zero _ _)

abbrev REuclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

def gaussianEuclidean (d : ℕ) : 𝓢(REuclidean d,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d))
    (normalizedPacket d 0)

theorem gaussianEuclidean_ne_zero (d : ℕ) (x : REuclidean d) :
    gaussianEuclidean d x ≠ 0 := normalizedPacket_ne_zero d 0 _

def pureImagParam {d : ℕ} (ξ : REuclidean d) : Fin d→ℂ :=
  fun i => -(2 * (Real.pi:ℂ) * Complex.I * (ξ i:ℂ)) / (Real.sqrt 2:ℂ)

theorem pureImagParam_scale {d : ℕ} (ξ : REuclidean d) (i : Fin d) :
    (Real.sqrt 2:ℂ) * pureImagParam ξ i =
      -(2 * (Real.pi:ℂ) * Complex.I * (ξ i:ℂ)) := by
  have h : (Real.sqrt 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  unfold pureImagParam
  field_simp

def packetScale {d : ℕ} (u : Fin d→ℂ) : ℂ := ∏ i, Complex.exp (-(u i)^2/2)

theorem packetScale_ne_zero {d : ℕ} (u : Fin d→ℂ) : packetScale u ≠ 0 := by
  unfold packetScale
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => Complex.exp_ne_zero _)

theorem char_product {d : ℕ} (ξ x : REuclidean d) :
    phase ξ x = ∏ i, Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*(ξ i:ℂ)*(x i:ℂ))) := by
  rw [phase, Real.fourierChar_apply, ← Complex.exp_sum, PiLp.inner_apply]
  congr 1
  simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum]
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pureImag_packet {d : ℕ} (ξ : REuclidean d) (x : REuclidean d) :
    normalizedPacket d (pureImagParam ξ) (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d) x) =
      packetScale (pureImagParam ξ) * phase ξ x * gaussianEuclidean d x := by
  rw [normalizedPacket_apply, gaussianEuclidean, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, normalizedPacket_apply, packetScale, char_product]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply, Pi.zero_apply,
    mul_zero, zero_mul, zero_pow (by decide : 2≠0), zero_div, add_zero, sub_zero]
  rw [pureImagParam_scale]
  have hex : Complex.exp (-(x i:ℂ)^2/2 +
      (-(2*(Real.pi:ℂ)*Complex.I*(ξ i:ℂ)))*(x i:ℂ) - (pureImagParam ξ i)^2/2) =
      Complex.exp (-(pureImagParam ξ i)^2/2) *
      Complex.exp (-(2*(Real.pi:ℂ)*Complex.I*(ξ i:ℂ)*(x i:ℂ))) *
      Complex.exp (-(x i:ℂ)^2/2) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [hex]
  ring

def pullFromEuclidean (d : ℕ) :
    𝓢(REuclidean d,ℂ) →L[ℂ] 𝓢(Fin d→ℝ,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d)).symm

theorem pullFromEuclidean_surj (d : ℕ) : Function.Surjective (pullFromEuclidean d) := by
  intro f
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d)) f, ?_⟩
  ext x
  rfl

theorem pull_modulated (d : ℕ) (ξ : REuclidean d) :
    pullFromEuclidean d (modulated (gaussianEuclidean d) ξ) =
      (packetScale (pureImagParam ξ))⁻¹ • normalizedPacket d (pureImagParam ξ) := by
  ext x
  let y := (EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d)).symm x
  have hy : EuclideanSpace.equiv (𝕜:=ℝ) (ι:=Fin d) y = x := rfl
  have h := pureImag_packet ξ y
  rw [hy] at h
  change modulated (gaussianEuclidean d) ξ y = _
  rw [modulated_apply, smul_apply, smul_eq_mul, h]
  field_simp [packetScale_ne_zero]

/-- Full Schwartz-topology density of the paper's actual normalized packets,
including arbitrary finite dimension and the empty oscillator block. -/
theorem normalizedPacket_dense (d : ℕ) :
    Dense (↑(Submodule.span ℂ (range (normalizedPacket d))) : Set 𝓢(Fin d→ℝ,ℂ)) := by
  have h := (pullFromEuclidean_surj d).denseRange.dense_image (pullFromEuclidean d).continuous
    (modulated_dense (gaussianEuclidean d) (gaussianEuclidean_ne_zero d))
  refine h.mono ?_
  rintro y ⟨v,hv,rfl⟩
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨ξ,rfl⟩ := hx
      rw [pull_modulated]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  | zero => simp
  | add x z hx hz ihx ihz =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihz
  | smul a x hx ih =>
      rw [map_smul]
      exact Submodule.smul_mem _ _ ih

end WignerPaperIFixedPacket
end
