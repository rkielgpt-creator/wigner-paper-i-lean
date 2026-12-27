module
public import MoyalPackets
public import StrongPackets

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate
variable {d : ℕ} {F G H : PhysicalH d}

def packetSpace (d : ℕ) := Submodule.span ℂ (range (@packetLp d))

def gramCoeff (F G : PhysicalH d) (s : Phase d) :=
  coeffTransform F s * conj (coeffTransform G s)

def GramLaw (F G : PhysicalH d) : Prop :=
  Integrable (gramCoeff F G) ∧
  (∫ s, gramCoeff F G s) = (moyalFactor d:ℂ) * ⟪G,F⟫

theorem GramLaw.zero (G : PhysicalH d) : GramLaw 0 G := by
  have h : gramCoeff (0:PhysicalH d) G = 0 := by
    funext s
    simp [gramCoeff,coeffTransform]
  simp [GramLaw,h]

theorem GramLaw.add (hf : GramLaw F H) (hg : GramLaw G H) : GramLaw (F+G) H := by
  have he : gramCoeff (F+G) H = gramCoeff F H + gramCoeff G H := by
    funext s
    simp [gramCoeff,coeffTransform,inner_add_right,add_mul]
  rw [GramLaw,he]
  refine ⟨hf.1.add hg.1,?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hf.1 hg.1,hf.2,hg.2,inner_add_right,mul_add]

theorem GramLaw.smul (hf : GramLaw F G) (c : ℂ) : GramLaw (c • F) G := by
  have he : gramCoeff (c • F) G = fun s => c * gramCoeff F G s := by
    funext s
    simp [gramCoeff,coeffTransform,inner_smul_right,mul_assoc]
  rw [GramLaw,he]
  refine ⟨hf.1.const_mul _,?_⟩
  rw [integral_const_mul,hf.2,inner_smul_right]
  ring

theorem GramLaw.symm (hf : GramLaw F G) : GramLaw G F := by
  have he : gramCoeff G F = fun s => conj (gramCoeff F G s) := by
    funext s
    simp [gramCoeff,mul_comm]
  rw [GramLaw,he]
  refine ⟨hf.1.norm.mono' (continuous_conj.comp_aestronglyMeasurable hf.1.aestronglyMeasurable)
    (Eventually.of_forall fun x => le_of_eq (norm_conj _)),?_⟩
  rw [integral_conj,hf.2,map_mul,conj_ofReal,inner_conj_symm]

theorem packetSpace_gram (hf : F ∈ packetSpace d) (hg : G ∈ packetSpace d) : GramLaw F G := by
  unfold packetSpace at hf hg
  induction hf using Submodule.span_induction with
  | zero => exact GramLaw.zero _
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c _ _ h => exact h.smul c
  | mem _ h =>
    obtain ⟨z,rfl⟩ := h
    apply GramLaw.symm
    induction hg using Submodule.span_induction with
    | zero => exact GramLaw.zero _
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul c _ _ h => exact h.smul c
    | mem _ h =>
      obtain ⟨w,rfl⟩ := h
      exact ⟨coeffTransform_pair_integrable w z,coeffTransform_pair_integral w z⟩

theorem coherent_cont (d : ℕ) : Continuous (@coherent d) := by
  have h : Continuous (@param d) := by
    unfold param classicalParam
    fun_prop
  simp_rw [show (@coherent d) = fun s => exp (-(lengthSq s : ℂ)) • packetLp (param s) from
    funext coherent_packet]
  have hh : Continuous (fun s : Phase d => exp (-(lengthSq s : ℂ))) := by
    simp_rw [length_sum]
    fun_prop
  exact hh.smul ((packetLp_continuous d).comp h)

theorem packetSpace_coeff (hf : F ∈ packetSpace d) : MemLp (coeffTransform F) 2 volume := by
  have he : Continuous (coeffTransform F) := (coherent_cont d).inner continuous_const
  apply (memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).mpr
  have hh := (packetSpace_gram hf hf).1.norm
  simpa only [gramCoeff,norm_mul,norm_conj,←sq] using hh

abbrev PhaseLp (d : ℕ) := Lp ℂ 2 (volume : Measure (Phase d))

theorem phase_sq (A : PhaseLp d) : (∫ s, ‖A s‖^2) = ‖A‖^2 := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,ofReal_pow]
  have h : ⟪A,A⟫ = (‖A‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [←h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  rw [ofReal_pow]
  rw [inner_self_eq_norm_sq_to_K]
  rfl

theorem GramLaw.integral (hf : GramLaw F F) :
    (∫ s, ‖coeffTransform F s‖^2) = moyalFactor d * ‖F‖^2 := by
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal,ofReal_mul,ofReal_pow]
  have h : ⟪F,F⟫ = (‖F‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [←h,←hf.2]
  apply integral_congr_ae
  filter_upwards with x
  rw [ofReal_pow,gramCoeff,←RCLike.inner_apply]
  rw [inner_self_eq_norm_sq_to_K]
  rfl

#print axioms packetSpace_gram
#print axioms GramLaw.integral
end Flandrin.Graph
