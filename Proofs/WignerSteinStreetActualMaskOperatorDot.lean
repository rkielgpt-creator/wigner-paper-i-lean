module
public import WignerSteinStreetActualContinuousPositivePowerDot
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

@[expose] public section
/-! Both almost-orthogonal pair orientations for the actual two-axis
dyadic family, including arbitrarily separated rectangles and the
bounded finite remaining scales. Reflection is the literal inverse
Cayley factor, not an assumed second AO estimate. -/
noncomputable section
namespace WignerPaperISteinStreet
attribute [local instance] realPlaneHaar
open Matrix Complex MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator ComplexConjugate BigOperators ContDiff InnerProductSpace

def actualDyadicScaleDot (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem actualDyadicScale_mem_dot (n : ℕ) : actualDyadicScaleDot n∈Set.Ioc (0:ℝ) 1 := by
  unfold actualDyadicScaleDot
  exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem actualDyadicScale_finer_ratio_dot (m n : ℕ) (h : n≤m) :
    |actualDyadicScaleDot m / max (actualDyadicScaleDot m) (actualDyadicScaleDot n)| =
      (1/2:ℝ)^(m-n) := by
  have hmn : actualDyadicScaleDot m≤actualDyadicScaleDot n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hn := (actualDyadicScale_mem_dot n).1
  have hm := (actualDyadicScale_mem_dot m).1
  have he : actualDyadicScaleDot m=(1/2:ℝ)^(m-n)*actualDyadicScaleDot n := by
    unfold actualDyadicScaleDot
    rw [←pow_add,Nat.sub_add_cancel h]
  rw [max_eq_right hmn,abs_of_nonneg (div_nonneg hm.le hn.le),he]
  field_simp [hn.ne']

theorem maskDyadicLambda_symm_dot (i j : ℕ×ℕ) :
    maskDyadicLambdaDot i j=maskDyadicLambdaDot j i := by
  simp only [maskDyadicLambdaDot,maskMaxDistDot,Nat.dist_comm]

theorem maskDyadicLambda_ratio_dot (i j : ℕ×ℕ) :
    (1/2:ℝ)^(maskMaxDistDot i j)≤(maskDyadicLambdaDot i j)^41 := by
  unfold maskDyadicLambdaDot
  rw [←pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.div_mul_le_self _ _)

def maskFineRatioActualDot (axis : Bool) (i j : ℕ×ℕ) : ℝ :=
  reserveFineRatioDot axis (max (actualDyadicScaleDot i.1) (actualDyadicScaleDot j.1))
    (max (actualDyadicScaleDot i.2) (actualDyadicScaleDot j.2))
    (actualDyadicScaleDot i.1) (actualDyadicScaleDot i.2)

theorem maskFineRatio_choice_dot (i j : ℕ×ℕ) :
    (∃ axis,maskFineRatioActualDot axis i j≤(maskDyadicLambdaDot i j)^41) ∨
    (∃ axis,maskFineRatioActualDot axis j i≤(maskDyadicLambdaDot i j)^41) := by
  have hlam:=maskDyadicLambda_ratio_dot i j
  by_cases haxis : Nat.dist i.2 j.2≤Nat.dist i.1 j.1
  · rw [maskMaxDistDot,max_eq_left haxis] at hlam
    by_cases h : j.1≤ i.1
    · apply Or.inl
      refine ⟨false,?_⟩
      rw [maskFineRatioActualDot,reserveFineRatioDot,if_neg (by decide : false ≠ true),
        actualDyadicScale_finer_ratio_dot _ _ h]
      rwa [Nat.dist_eq_sub_of_le_right h] at hlam
    · have hh : i.1≤j.1 := le_of_not_ge h
      apply Or.inr
      refine ⟨false,?_⟩
      rw [maskFineRatioActualDot,reserveFineRatioDot,if_neg (by decide : false ≠ true),
        actualDyadicScale_finer_ratio_dot _ _ hh]
      rwa [Nat.dist_eq_sub_of_le hh] at hlam
  · have haxis' : Nat.dist i.1 j.1≤Nat.dist i.2 j.2 := le_of_not_ge haxis
    rw [maskMaxDistDot,max_eq_right haxis'] at hlam
    by_cases h : j.2≤ i.2
    · apply Or.inl
      refine ⟨true,?_⟩
      rw [maskFineRatioActualDot,reserveFineRatioDot,if_pos (rfl : true = true),
        actualDyadicScale_finer_ratio_dot _ _ h]
      rwa [Nat.dist_eq_sub_of_le_right h] at hlam
    · have hh : i.2≤j.2 := le_of_not_ge h
      apply Or.inr
      refine ⟨true,?_⟩
      rw [maskFineRatioActualDot,reserveFineRatioDot,if_pos (rfl : true = true),
        actualDyadicScale_finer_ratio_dot _ _ hh]
      rwa [Nat.dist_eq_sub_of_le hh] at hlam

def reflectedProfileDot (ψ : ℝ→ℂ) (t : ℝ) : ℂ := conj (ψ (-t))

theorem ScalarCancellationProfileDot.negInput {r A : ℝ} {ψ : ℝ→ℂ}
    (h : ScalarCancellationProfileDot r A ψ) :
    ScalarCancellationProfileDot r A (fun t=>ψ (-t)) := by
  refine ⟨h.smooth.comp contDiff_id.neg,?_,?_,?_,?_⟩
  · intro t ht
    exact h.vanish (-t) (by simpa using ht)
  · have hN : MeasurePreserving (MeasurableEquiv.neg ℝ) :=
      Measure.measurePreserving_neg volume
    exact (hN.integral_comp' ψ).trans h.cancel
  · intro t; exact h.norm_bound (-t)
  · intro t
    have hN : HasDerivAt (fun u : ℝ=>-u) (-1) t := (hasDerivAt_id t).neg
    have hD := ((h.smooth.differentiable (by simp) (-t)).hasDerivAt).scomp t hN
    change ‖deriv (ψ ∘ Neg.neg) t‖ ≤ A
    rw [hD.deriv]
    simpa [Function.comp_def] using h.deriv_bound (-t)

theorem ScalarCancellationProfileDot.reflect {r A : ℝ} {ψ : ℝ→ℂ}
    (h : ScalarCancellationProfileDot r A ψ) :
    ScalarCancellationProfileDot r A (reflectedProfileDot ψ) :=
  h.negInput.conj

/-- The adjoint of an actual two-axis atom is the forward atom with
both one-variable profiles reflected and conjugated. The inverse
Cayley identity and the measure-preserving double negation are exact. -/
theorem actualAtomKernel_reflect_adjoint_dot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (c e δ η : ℝ) :
    (integratedKernelDot (actualAtomKernelDot hψ hχ false c e δ η)).adjoint =
      integratedKernelDot (actualAtomKernelDot hψ.reflect hχ.reflect false c e δ η) := by
  rw [actualAtomKernel_integrated_adjoint_dot hψ hχ c e δ η]
  apply ContinuousLinearMap.ext
  intro x
  rw [integratedKernel_apply_dot,integratedKernel_apply_dot]
  let F := fun p : ℝ×ℝ=>
    (actualAtomKernelDot hψ.reflect hχ.reflect false c e δ η).weight p •
      (actualAtomKernelDot hψ.reflect hχ.reflect false c e δ η).action p x
  change _=∫ p,F p
  have hN : MeasurePreserving (MeasurableEquiv.neg (ℝ×ℝ)) :=
    Measure.measurePreserving_neg volume
  rw [←hN.integral_comp' F]
  apply integral_congr_ae
  filter_upwards with p
  simp [F,actualAtomKernelDot,actualAtomWeightDot,actualAtomGroupDot,reflectedProfileDot,
    gammaInv,map_mul,Prod.fst_neg,Prod.snd_neg]

def actualDyadicAtomDot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (c e : ℝ) (i : ℕ×ℕ) : AmbientL2Dot→L[ℂ]AmbientL2Dot :=
  integratedKernelDot (actualAtomKernelDot hψ hχ false c e
    (actualDyadicScaleDot i.1) (actualDyadicScaleDot i.2))

theorem actualDyadicAtom_reflect_dot {r A : ℝ} {ψ χ : ℝ→ℂ}
    (hψ : ScalarCancellationProfileDot r A ψ) (hχ : ScalarCancellationProfileDot r A χ)
    (c e : ℝ) (i : ℕ×ℕ) :
    (actualDyadicAtomDot hψ hχ c e i).adjoint =
      actualDyadicAtomDot hψ.reflect hχ.reflect c e i :=
  actualAtomKernel_reflect_adjoint_dot hψ hχ c e _ _

/-- Uniform pair norm for all dyadic scales, including the finitely
many near-distance bins where the fine-scale smoothing threshold need
not hold. The coefficient C is independent of the indices, mask and
central scale. -/
theorem actualDyadicPair42_both_dot (e : ℝ) (he : 0<e) :
    ∃ r : ℝ,0<r ∧ r≤1 ∧ ∀ A : ℝ,1≤A → ∃ C : ℝ,1≤C ∧
      ∀ i j : ℕ×ℕ,∀ ψj χj ψk χk : ℝ→ℂ,
      ∀ hψj : ScalarCancellationProfileDot r A ψj,
      ∀ hχj : ScalarCancellationProfileDot r A χj,
      ∀ hψk : ScalarCancellationProfileDot r A ψk,
      ∀ hχk : ScalarCancellationProfileDot r A χk,∀ c : ℝ,
      ‖star (actualDyadicAtomDot hψj hχj c e i)*actualDyadicAtomDot hψk hχk c e j‖^42
        ≤ C*maskDyadicLambdaDot i j ∧
      ‖actualDyadicAtomDot hψj hχj c e i*star (actualDyadicAtomDot hψk hχk c e j)‖^42
        ≤ C*maskDyadicLambdaDot i j := by
  obtain ⟨r,lam₀,hr,hr1,hlam₀,hlam₀1,hFine⟩:=actualDyadicPairPow42_fine_dot e he
  refine ⟨r,hr,hr1,?_⟩
  intro A hA
  obtain ⟨C0,hC0,hFineB⟩:=hFine A hA
  let B := (2*r*A)^2
  let C := max C0 (B^84/lam₀)
  have hB : 0≤B := by dsimp [B]; positivity
  have hC : 1≤C := hC0.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  have hFirst : ∀ (i j : ℕ×ℕ) (ψj χj ψk χk : ℝ→ℂ)
      (hψj : ScalarCancellationProfileDot r A ψj)
      (hχj : ScalarCancellationProfileDot r A χj)
      (hψk : ScalarCancellationProfileDot r A ψk)
      (hχk : ScalarCancellationProfileDot r A χk) (c : ℝ),
      ‖star (actualDyadicAtomDot hψj hχj c e i)*actualDyadicAtomDot hψk hχk c e j‖^42
        ≤ C*maskDyadicLambdaDot i j := by
    intro i j ψj χj ψk χk hψj hχj hψk hχk c
    let Tj := actualDyadicAtomDot hψj hχj c e i
    let Tk := actualDyadicAtomDot hψk hχk c e j
    let lam := maskDyadicLambdaDot i j
    have hlam : 0<lam := by dsimp [lam,maskDyadicLambdaDot]; positivity
    change ‖star Tj*Tk‖^42≤C*lam
    by_cases hsmall : lam≤lam₀
    · rcases maskFineRatio_choice_dot i j with ⟨axis,haxis⟩|⟨axis,haxis⟩
      · have hh := hFineB (actualDyadicScaleDot i.1) (actualDyadicScaleDot i.2)
          (actualDyadicScaleDot j.1) (actualDyadicScaleDot j.2)
          (actualDyadicScale_mem_dot _) (actualDyadicScale_mem_dot _)
          (actualDyadicScale_mem_dot _) (actualDyadicScale_mem_dot _) axis
          ψj χj ψk χk hψj hχj hψk hχk c lam hlam hsmall haxis
        exact (by simpa [Tj,Tk,actualDyadicAtomDot,ContinuousLinearMap.star_eq_adjoint] using hh :
          ‖star Tj*Tk‖^42≤C0*lam).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le)
      · have hh := hFineB (actualDyadicScaleDot j.1) (actualDyadicScaleDot j.2)
          (actualDyadicScaleDot i.1) (actualDyadicScaleDot i.2)
          (actualDyadicScale_mem_dot _) (actualDyadicScale_mem_dot _)
          (actualDyadicScale_mem_dot _) (actualDyadicScale_mem_dot _) axis
          ψk χk ψj χj hψk hχk hψj hχj c lam hlam hsmall haxis
        have hrev : ‖star Tk*Tj‖^42≤C0*lam := by
          simpa [Tj,Tk,actualDyadicAtomDot,ContinuousLinearMap.star_eq_adjoint] using hh
        have heq : ‖star Tj*Tk‖=‖star Tk*Tj‖ := by
          rw [←norm_star (star Tj*Tk),star_mul,star_star]
        exact (by rwa [heq] : ‖star Tj*Tk‖^42≤C0*lam).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le)
    · have hTj : ‖Tj‖≤B := actualAtomKernel_norm_bound_dot hr (by linarith) hψj hχj false c e _ _
      have hTk : ‖Tk‖≤B := actualAtomKernel_norm_bound_dot hr (by linarith) hψk hχk false c e _ _
      have hP : ‖star Tj*Tk‖≤B^2 := by
        rw [pow_two]
        exact (norm_mul_le _ _).trans (mul_le_mul
          ((norm_star Tj).le.trans hTj) hTk (norm_nonneg _) hB)
      have hp : ‖star Tj*Tk‖^42≤B^84 := by
        have hh:=pow_le_pow_left₀ (norm_nonneg _) hP 42
        simpa only [←pow_mul] using hh
      calc
        _≤B^84:=hp
        _=(B^84/lam₀)*lam₀:=by field_simp [hlam₀.ne']
        _≤(B^84/lam₀)*lam:=mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (by positivity)
        _≤C*lam:=mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le
  intro i j ψj χj ψk χk hψj hχj hψk hχk c
  refine ⟨hFirst i j ψj χj ψk χk hψj hχj hψk hχk c,?_⟩
  have hh:=hFirst i j (reflectedProfileDot ψj) (reflectedProfileDot χj)
    (reflectedProfileDot ψk) (reflectedProfileDot χk)
      hψj.reflect hχj.reflect hψk.reflect hχk.reflect c
  rw [←actualDyadicAtom_reflect_dot hψj hχj c e i,
    ←actualDyadicAtom_reflect_dot hψk hχk c e j] at hh
  simpa [←ContinuousLinearMap.star_eq_adjoint] using hh

/-- Exact arbitrary finite masked operator bound, with no condition on
which dyadic rectangles are present, other than the author's injective
index assignment. -/
theorem actualDyadicMask_operator_bound_dot (e : ℝ) (he : 0<e) :
    ∃ r : ℝ,0<r ∧ r≤1 ∧ ∀ A : ℝ,1≤A → ∃ L : ℝ,0≤L ∧
      ∀ (I : Type) [Fintype I] (ι : I→ℕ×ℕ),Function.Injective ι →
      ∀ ψ χ : I→ℝ→ℂ,∀ hψ : ∀ i,ScalarCancellationProfileDot r A (ψ i),
      ∀ hχ : ∀ i,ScalarCancellationProfileDot r A (χ i),∀ c : ℝ,
      ‖∑ i : I,actualDyadicAtomDot (hψ i) (hχ i) c e (ι i)‖≤L := by
  obtain ⟨r,hr,hr1,hPairs⟩:=actualDyadicPair42_both_dot e he
  refine ⟨r,hr,hr1,?_⟩
  intro A hA
  obtain ⟨C,hC,hP⟩:=hPairs A hA
  refine ⟨C*(4*6888:ℝ)^2,by positivity,?_⟩
  intro I _ ι hι ψ χ hψ hχ c
  rcases subsingleton_or_nontrivial AmbientL2Dot with htriv | hnon
  · have hz : (∑ i : I,actualDyadicAtomDot (hψ i) (hχ i) c e (ι i)) = 0 :=
      ContinuousLinearMap.ext (fun _ => htriv.elim _ _)
    rw [hz,norm_zero]
    positivity
  apply maskCotlar_from_pair42_dot ι hι
    (fun i=>actualDyadicAtomDot (hψ i) (hχ i) c e (ι i)) C hC
  · intro i j; exact (hP (ι i) (ι j) (ψ i) (χ i) (ψ j) (χ j)
      (hψ i) (hχ i) (hψ j) (hχ j) c).1
  · intro i j; exact (hP (ι i) (ι j) (ψ i) (χ i) (ψ j) (χ j)
      (hψ i) (hχ i) (hψ j) (hχ j) c).2

#print axioms actualDyadicScale_finer_ratio_dot
#print axioms maskFineRatio_choice_dot
#print axioms ScalarCancellationProfileDot.reflect
#print axioms actualAtomKernel_reflect_adjoint_dot
#print axioms actualDyadicPair42_both_dot
#print axioms actualDyadicMask_operator_bound_dot
end WignerPaperISteinStreet
