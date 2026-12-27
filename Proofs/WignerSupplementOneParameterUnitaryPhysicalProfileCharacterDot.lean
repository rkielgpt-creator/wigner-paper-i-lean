module
public import WignerSupplementOneParameterActualUnitaryFiniteCotlarDot
public import WignerSupplementOneParameterActualCentralProductChartDot
public import WignerSupplementOneAxisAtomDot
public import WignerSupplementGeneralLineOrbitDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter MeasureTheory Complex Flandrin.Graph WignerPaperISteinStreet Wigner.SupplementPV
open scoped ENNReal InnerProductSpace BigOperators ComplexConjugate

/-- Literal normalized physical one-variable profile. -/
def oneParamPhysicalAtomProfileDot (r : ℝ) (ψ : ℝ→ℂ) (t : ℝ) : ℂ :=
  (r:ℂ)⁻¹*ψ (t/r)

theorem oneParamPhysicalAtomProfile_integrable_dot {r A : ℝ} {ψ : ℝ→ℂ}
    (hr : 0<r) (hψ : ScalarCancellationProfileDot 3 A ψ) :
    Integrable (oneParamPhysicalAtomProfileDot r ψ) volume := by
  have hc : Continuous (oneParamPhysicalAtomProfileDot r ψ) :=
    continuous_const.mul (hψ.smooth.continuous.comp (continuous_id.div_const r))
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a:= -(3*r)) (b:=3*r))
  intro t ht
  apply abs_le.mp
  by_contra! hh
  apply ht
  unfold oneParamPhysicalAtomProfileDot
  have hz : ψ (t/r)=0 := by
    apply hψ.vanish
    rw [abs_div,abs_of_pos hr]
    exact (le_div_iff₀ hr).mpr hh.le
  rw [hz,mul_zero]

section Physical
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : OneParamStrongUnitaryActionDot G H) (g : ℝ→G) (hg : Continuous g)

/-- Exact vectorwise physical profile rescaling, by the author's
already native scalar change of variables applied against every
Hilbert matrix coefficient. The physical r^{-1} factor is kept
and cancels against the actual real Lebesgue Jacobian. -/
theorem oneParamUnitaryPhysicalAtom_rescale_dot {r : ℝ} (hr : 0<r)
    (ψ : ℝ→ℂ) (hψ : Integrable ψ volume)
    (hPhysical : Integrable (oneParamPhysicalAtomProfileDot r ψ) volume) :
    oneParamUnitaryAtomDot U g hg 1 (oneParamPhysicalAtomProfileDot r ψ) hPhysical=
      oneParamUnitaryAtomDot U g hg r ψ hψ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro v
  rw [oneParamUnitaryAtomDot,oneParamUnitaryAtomDot,integratedKernel_inner_dot,integratedKernel_inner_dot]
  change (∫ t,((r:ℂ)⁻¹*ψ (t/r))*⟪v,U.act (g (1*t)) x⟫_ℂ)=
      ∫ t,ψ t*⟪v,U.act (g (r*t)) x⟫_ℂ
  simp only [one_mul]
  simpa only [Wigner.SupplementLine.lineNormalizedBump,Complex.ofReal_one,one_mul] using
    Wigner.SupplementLine.lineAtom_rescale_dot (a:=1) (by norm_num) hr ψ
      (fun t=>⟪v,U.act (g t) x⟫_ℂ)

/-- Exact literal original unmodulated unit-amplitude dyadic
profile is the finite sum of its normalized vectorwise atoms.
All integrals are genuinely integrable, and arbitrary finite
subsets of scales are retained. -/
theorem oneParamUnitaryPhysicalProfile_eq_sum_dot (r : ℝ) (hr : 0<r)
    (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ) {J : ℕ→ℝ}
    (hψ : ∀ i∈s,PaperDyadicBumpDot J (ψ i)) :
    let k := generalLineProfileDot r s ψ 0 (fun _=>1)
    let hk := generalLineProfile_integrable_dot r hr s ψ hψ 0 (fun _=>1) continuous_const
    oneParamUnitaryAtomDot U g hg 1 k hk=
      ∑ i : ↥s,oneParamUnitaryAtomDot U g hg (scale r i.val) (ψ i.val)
        (generalStreetPaperProfile_three_dot J (hψ i i.property)).integrable := by
  classical
  let k := generalLineProfileDot r s ψ 0 (fun _=>1)
  let k₀ := fun i : ↥s=>oneParamPhysicalAtomProfileDot (scale r i.val) (ψ i.val)
  let hP := fun i : ↥s=>generalStreetPaperProfile_three_dot J (hψ i i.property)
  let hKi := fun i : ↥s=>oneParamPhysicalAtomProfile_integrable_dot (scale_pos hr i.val) (hP i)
  have hProfile (t : ℝ) : k t=∑ i : ↥s,k₀ i t := by
    simp only [k,k₀,generalLineProfileDot,shiftCharacterDot,zero_mul,Complex.ofReal_zero,
      Complex.exp_zero,mul_one,one_mul,oneParamPhysicalAtomProfileDot]
    exact (s.sum_coe_sort (fun i => (scale r i : ℂ)⁻¹ * ψ i (t / scale r i))).symm
  apply ContinuousLinearMap.ext
  intro x
  rw [oneParamUnitaryAtom_apply_dot]
  simp only [FunLike.coe_sum,Finset.sum_apply]
  have hI (i : ↥s) : Integrable (fun t=>k₀ i t • U.act (g (1*t)) x) volume :=
    vectorKernelIntegrable_dot (oneParamSignedUnitaryAtomKernelDot U g hg true 1 (k₀ i) (hKi i)) x
  change (∫ t, k t • U.act (g (1*t)) x) = _
  simp_rw [hProfile,Finset.sum_smul]
  rw [integral_finsetSum _ (fun i _=>hI i)]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _=oneParamUnitaryAtomDot U g hg 1 (k₀ i) (hKi i) x :=
      (oneParamUnitaryAtom_apply_dot U g hg 1 (k₀ i) (hKi i) x).symm
    _=_ := congrArg (fun T : H→L[ℂ]H=>T x)
      (oneParamUnitaryPhysicalAtom_rescale_dot U g hg (scale_pos hr i.val) (ψ i.val)
        (hP i).integrable (hKi i))

end Physical

section Character
variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Literal lift of a strongly continuous unitary action to the
actual central product group. The character of the real center
has modulus one, and its exact multiplication law gives the
unitary representation law for arbitrary frequency. -/
def OneParamStrongUnitaryActionDot.centralCharacter
    (U : OneParamStrongUnitaryActionDot G H) (a : ℝ) :
    OneParamStrongUnitaryActionDot (G×Multiplicative ℝ) H where
  act z := shiftCharacterDot a z.2.toAdd • U.act z.1
  one x := by
    change shiftCharacterDot a (0:ℝ) • U.act 1 x=x
    simp only [shiftCharacterDot,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul,U.one]
  mul z w x := by
    change shiftCharacterDot a (z.2.toAdd+w.2.toAdd) • U.act (z.1*w.1) x =
      shiftCharacterDot a z.2.toAdd • U.act z.1 (shiftCharacterDot a w.2.toAdd • U.act w.1 x)
    rw [oneParamCentralLine_character_add_dot,U.mul,map_smul,smul_smul]
  norm_map z x := by
    change ‖shiftCharacterDot a z.2.toAdd • U.act z.1 x‖=‖x‖
    rw [norm_smul,shiftCharacter_norm_dot,U.norm_map,one_mul]
  strong x := by
    have hχ : Continuous (shiftCharacterDot a) :=
      continuous_iff_continuousAt.mpr (fun t=>(char_hasDeriv a t).continuousAt)
    have hClock : Continuous (fun t : Multiplicative ℝ=>t.toAdd) :=
      ((Homeomorph.ofAdd : ℝ ≃ₜ Multiplicative ℝ).symm).continuous
    exact (hχ.comp (hClock.comp continuous_snd)).smul ((U.strong x).comp continuous_fst)

/-- The actual central character inserts exactly the original
modulation factor, not an approximate phase or a frequency
restriction. The original physical group curve is unchanged. -/
theorem oneParamCentralCharacter_lineIntegral_dot (U : OneParamStrongUnitaryActionDot G H)
    (g : ℝ→G) (r : ℝ) (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ) (a : ℝ) (x : H) :
    (∫ t,generalLineProfileDot r s ψ 0 (fun _=>1) t •
      (U.centralCharacter a).act (g t,Multiplicative.ofAdd t) x)=
    ∫ t,generalLineProfileDot r s ψ a (fun _=>1) t • U.act (g t) x := by
  apply integral_congr_ae
  filter_upwards with t
  change generalLineProfileDot r s ψ 0 (fun _=>1) t •
    (shiftCharacterDot a t • U.act (g t) x)=
      generalLineProfileDot r s ψ a (fun _=>1) t • U.act (g t) x
  rw [smul_smul,oneParamCentralLine_profile_character_dot]

end Character

#check oneParamPhysicalAtomProfileDot
#print axioms oneParamPhysicalAtomProfileDot
#check oneParamPhysicalAtomProfile_integrable_dot
#print axioms oneParamPhysicalAtomProfile_integrable_dot
#check oneParamUnitaryPhysicalAtom_rescale_dot
#print axioms oneParamUnitaryPhysicalAtom_rescale_dot
#check oneParamUnitaryPhysicalProfile_eq_sum_dot
#print axioms oneParamUnitaryPhysicalProfile_eq_sum_dot
#check OneParamStrongUnitaryActionDot.centralCharacter
#print axioms OneParamStrongUnitaryActionDot.centralCharacter
#check oneParamCentralCharacter_lineIntegral_dot
#print axioms oneParamCentralCharacter_lineIntegral_dot

end Wigner.Supplement51.Parametric
