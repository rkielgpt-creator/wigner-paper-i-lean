module
public import OpposingRetainedJoint

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped ComplexConjugate Pointwise

/-- For compact physical data the four integrations are absolutely
convergent on every fixed band, even for the unbounded exterior
energy region. No uniform bound on this absolute integral is used. -/
theorem retained_joint_integrable {e L R q η l u : ℝ} (he : 0 < e) (hR : 0 < R)
    (hql : 0 < q*l) (j ℓ : ℕ) {χ χz : ℝ → ℝ} (hχ : Continuous χ) (hz : Continuous χz)
    (hχs : HasCompactSupport χ) {E : ℝ × ℝ → ℝ} (hE : Continuous E)
    {v f : ℝ → ℂ} (hv : Continuous v) (hf : Continuous f)
    (hvs : HasCompactSupport v) (hfs : HasCompactSupport f) :
    Integrable (retainedJointEntry e L R q η j ℓ χ χz E v f) (retainedJointMeasure q l u) := by
  let S := Icc (q*l) (q*u)
  let T := (center (shearB e)) '' S + tsupport χ
  let B := S ×ˢ T ×ˢ tsupport v ×ˢ tsupport f
  let μ : Measure RetainedJointPoint := volume.prod (volume.prod (volume.prod volume))
  let F := retainedJointEntry e L R q η j ℓ χ χz E v f
  have hT : IsCompact T := (isCompact_Icc.image (by unfold center;fun_prop)).add hχs
  have hB : IsCompact B := isCompact_Icc.prod (hT.prod (hvs.prod hfs))
  have hF : ContinuousOn F B :=
    retained_joint_continuous he hR j ℓ hχ hz hE hv hf (fun _ hp => hql.trans_le hp.1.1)
  have hI : Integrable (B.indicator F) μ :=
    (hF.integrableOn_compact hB).integrable_indicator hB.measurableSet
  unfold retainedJointMeasure
  simp only [Measure.prod_restrict]
  refine hI.integrableOn.congr_fun ?_ (measurableSet_Icc.prod
    (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi)))
  rintro ⟨τ,t,U,V⟩ ⟨hτ,_,_,_⟩
  by_cases hp : (τ,t,U,V) ∈ B
  · exact indicator_of_mem hp _
  rw [indicator_of_notMem hp]
  by_contra hn
  have hχ' : χ (t-center (shearB e) τ) ≠ 0 := by
    intro h
    exact hn (by simp [retainedJointEntry,retainedOriginalModeValue,retainedOriginalMask,h])
  have hv' : v U ≠ 0 := by
    intro h
    exact hn (by simp [retainedJointEntry,retainedOriginalModeValue,h])
  have hf' : f V ≠ 0 := by
    intro h
    exact hn (by simp [retainedJointEntry,retainedOriginalModeValue,h])
  apply hp
  exact ⟨hτ,⟨_,⟨τ,hτ,rfl⟩,_,subset_closure hχ',by ring⟩,subset_closure hv',subset_closure hf'⟩

theorem retained_joint_fubini {q l u : ℝ} {F : RetainedJointPoint → ℂ}
    (hi : Integrable F (retainedJointMeasure q l u)) :
    (∫ p, F p ∂retainedJointMeasure q l u) =
      ∫ τ in Icc (q*l) (q*u), ∫ t in Ioi (0:ℝ), ∫ U in Ioi (0:ℝ), ∫ V in Ioi (0:ℝ),
        F (τ,t,U,V) := by
  unfold retainedJointMeasure at *
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with τ hτ
  rw [integral_prod _ hτ]
  apply integral_congr_ae
  filter_upwards [hτ.prod_right_ae] with t ht
  exact integral_prod _ ht

#print axioms retained_joint_integrable
#print axioms retained_joint_fubini
end Wigner.Opposing.Tube
