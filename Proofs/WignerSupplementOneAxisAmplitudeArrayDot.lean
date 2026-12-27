module
public import WignerSupplementOneAxisAtomDot
public import WignerSteinStreetRawL2ShiftDot

@[expose] public section

/-! # Original lineArray scalar normalization and actual amplitude

The actual paper weight is lineAmplitude d e u t · lineArray.
The constant part at t=0 uses the proved uniform unweighted
array operator. The genuine first-derivative remainder costs
O(a·2^-j) in L¹, so it sums geometrically, with the original
amplitude and time coordinate retained. The eventual smaller
StreetBump support still satisfies every original larger-support
hypothesis. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet Wigner.SupplementPV
  MeasureTheory Set Filter Metric Complex
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ContDiff Topology ENNReal InnerProductSpace ComplexConjugate BigOperators

def linePhysicalAtom (δ:ℝ) (ψ:ℝ→ℂ) (t:ℝ) := (δ:ℂ)⁻¹*ψ (t/δ)

theorem linePhysicalAtom_support_dot {a δ:ℝ} (hδ:0<δ) {J:ℕ→ℝ}
    {ψ:ℝ→ℂ} (h:StreetBump a J ψ) {t:ℝ}
    (ht:a/2*δ≤|t|) : linePhysicalAtom δ ψ t=0 := by
  unfold linePhysicalAtom
  rw [h.support _ (by rw [abs_div,abs_of_pos hδ];exact (le_div_iff₀ hδ).mpr ht),mul_zero]

theorem linePhysicalAtom_integrable_dot {a δ:ℝ} (ha:0<a) (hδ:0<δ) {J:ℕ→ℝ}
    {ψ:ℝ→ℂ} (h:StreetBump a J ψ) :
    Integrable (linePhysicalAtom δ ψ) volume := by
  have hc:Continuous (linePhysicalAtom δ ψ):=continuous_const.mul (h.smooth.continuous.comp (by fun_prop))
  apply hc.integrable_of_hasCompactSupport
  apply (isCompact_Icc (a:= -(a/2*δ)) (b:=a/2*δ)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact abs_le.mp (le_of_not_gt fun hh=>ht (linePhysicalAtom_support_dot hδ h hh.le))

theorem linePhysicalAtom_moment_integrable_dot {a δ:ℝ} (ha:0<a) (hδ:0<δ)
    {J:ℕ→ℝ} {ψ:ℝ→ℂ} (h:StreetBump a J ψ) :
    Integrable (fun t=>|t| * ‖linePhysicalAtom δ ψ t‖) volume := by
  have hc:Continuous (linePhysicalAtom δ ψ):=continuous_const.mul (h.smooth.continuous.comp (by fun_prop))
  have hS:HasCompactSupport (linePhysicalAtom δ ψ):=by
    apply (isCompact_Icc (a:= -(a/2*δ)) (b:=a/2*δ)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    exact abs_le.mp (le_of_not_gt fun hh=>ht (linePhysicalAtom_support_dot hδ h hh.le))
  exact (continuous_abs.mul hc.norm).integrable_of_hasCompactSupport hS.norm.mul_left

theorem linePhysicalAtom_norm_rescale_dot {a δ:ℝ} (ha:0<a) (hδ:0<δ)
    (ψ:ℝ→ℂ) (H:ℝ→ℝ) :
    (∫ t,‖linePhysicalAtom δ ψ t‖*H t)=
      ∫ z,‖lineNormalizedBump a ψ z‖*H (a*δ*z) := by
  let g:=fun t=>‖linePhysicalAtom δ ψ t‖*H t
  have hc:0<a*δ:=mul_pos ha hδ
  have he:(fun z:ℝ=>g ((a*δ) • z))=
      (a*δ)⁻¹ • (fun z=>‖lineNormalizedBump a ψ z‖*H (a*δ*z)) := by
    funext z
    simp only [g,linePhysicalAtom,lineNormalizedBump,norm_mul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hδ,Pi.smul_apply,smul_eq_mul]
    rw [show a*δ*z/δ=a*z by field_simp [hδ.ne']]
    field_simp [ha.ne',hδ.ne']
  have hh:(∫ z,g ((a*δ) • z))=(a*δ)⁻¹ • (∫ t,g t):=by
    rw [Measure.integral_comp_smul,Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr hc)]
  rw [he] at hh
  simp only [Pi.smul_def,integral_smul] at hh
  have h' := congrArg (fun z : ℝ => (a*δ) • z) hh
  simpa only [smul_inv_smul₀ hc.ne'] using h'.symm

theorem linePhysicalAtom_moment_bound_dot {a δ:ℝ} (ha:0<a) (hδ:0<δ)
    {J:ℕ→ℝ} {ψ:ℝ→ℂ} (h:StreetBump a J ψ) :
    (∫ t,|t| * ‖linePhysicalAtom δ ψ t‖)≤a*δ*lineBumpJetBound a J := by
  let β:=lineNormalizedBump a ψ
  have hβI:Integrable β volume:=(lineNormalizedBump_smooth_dot h).continuous.integrable_of_hasCompactSupport
    (lineNormalizedBump_hasCompactSupport_dot ha h)
  rw [show (∫ t,|t| * ‖linePhysicalAtom δ ψ t‖)=∫ t,‖linePhysicalAtom δ ψ t‖*|t| by simp_rw [mul_comm]]
  rw [linePhysicalAtom_norm_rescale_dot ha hδ ψ abs]
  calc
    _≤∫ z,a*δ*‖β z‖:=by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _=>by positivity)
        (hβI.norm.const_mul _) (Filter.Eventually.of_forall fun z=>by
          change ‖β z‖ * |a*δ*z| ≤ a*δ*‖β z‖
          by_cases hz:|z|≤1
          · rw [abs_mul,abs_of_pos (mul_pos ha hδ),mul_comm (a*δ) ‖β z‖]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hz) (norm_nonneg _)
          · rw [show β z=0 from lineNormalizedBump_support_dot ha h (by linarith [lt_of_not_ge hz]),
              norm_zero,zero_mul,mul_zero])
    _=a*δ*(∫ z,‖β z‖):=integral_const_mul _ _
    _≤_:=mul_le_mul_of_nonneg_left (lineNormalizedBump_integral_norm_dot ha h) (by positivity)

theorem lineBump_enlarge_support_dot {a b:ℝ} (h:a≤b) {J:ℕ→ℝ} {ψ:ℝ→ℂ}
    (hψ:StreetBump a J ψ) : StreetBump b J ψ :=
  ⟨hψ.smooth,fun t ht=>hψ.support t (by linarith),hψ.cancel,hψ.jets⟩

theorem lineArray_eq_atom_dot (m n:ℕ) (ψ:ℕ→ℝ→ℂ) (t:ℝ) :
    lineArray m n ψ t=∑ j∈Finset.range n,linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t := by
  simp [lineArray,linePhysicalAtom,scale]

theorem lineArray_measurable_dot {a:ℝ} {J:ℕ→ℝ} (m n:ℕ) (ψ:ℕ→ℝ→ℂ)
    (hψ:∀ j,StreetBump a J (ψ j)) : Measurable (lineArray m n ψ) := by
  have hcont:Continuous (lineArray m n ψ):=by
    rw [show lineArray m n ψ = fun t => ∑ j∈Finset.range n,linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t from funext (lineArray_eq_atom_dot m n ψ)]
    exact continuous_finsetSum _ fun j _=>continuous_const.mul ((hψ j).smooth.continuous.comp (by fun_prop))
  exact hcont.measurable

theorem lineArray_integrable_dot {a:ℝ} (ha:0<a) {J:ℕ→ℝ} (m n:ℕ)
    (ψ:ℕ→ℝ→ℂ) (hψ:∀ j,StreetBump a J (ψ j)) : Integrable (lineArray m n ψ) volume := by
  rw [show lineArray m n ψ = fun t => ∑ j∈Finset.range n,linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t from funext (lineArray_eq_atom_dot m n ψ)]
  exact integrable_finsetSum _ fun j _=>linePhysicalAtom_integrable_dot ha (by positivity) (hψ j)

theorem lineArray_support_dot {a:ℝ} (ha:0<a) {J:ℕ→ℝ} (m n:ℕ)
    (ψ:ℕ→ℝ→ℂ) (hψ:∀ j,StreetBump a J (ψ j)) {t:ℝ}
    (ht:a/2≤|t|) : lineArray m n ψ t=0 := by
  rw [lineArray_eq_atom_dot]
  apply Finset.sum_eq_zero
  intro j hj
  apply linePhysicalAtom_support_dot (by positivity) (hψ j)
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans ht

theorem lineArray_moment_bound_dot {a:ℝ} (ha:0<a) {J:ℕ→ℝ} (m n:ℕ)
    (ψ:ℕ→ℝ→ℂ) (hψ:∀ j,StreetBump a J (ψ j)) :
    (∫ t,|t| * ‖lineArray m n ψ t‖)≤2*a*lineBumpJetBound a J := by
  let Q:=lineBumpJetBound a J
  have hQQ : 0 ≤ Q := zero_le_one.trans (lineBumpJetBound_pos_dot a J)
  have hQ : 0 ≤ lineBumpJetBound a J := zero_le_one.trans (lineBumpJetBound_pos_dot a J)
  have hI(j:ℕ):Integrable (fun t=>|t| * ‖linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t‖) volume :=
    linePhysicalAtom_moment_integrable_dot ha (by positivity) (hψ j)
  have hS:Integrable (fun t=>∑ j∈Finset.range n,|t| * ‖linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t‖) volume:=
    integrable_finsetSum _ fun j _=>hI j
  calc
    _≤∫ t,∑ j∈Finset.range n,|t| * ‖linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t‖:=by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _=>by positivity) hS
      filter_upwards with t
      rw [lineArray_eq_atom_dot,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
    _=∑ j∈Finset.range n,∫ t,|t| * ‖linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t‖:=
      integral_finsetSum _ (fun j _=>hI j)
    _≤∑ j∈Finset.range n,a*((1/2:ℝ)^(m+j))*Q:=
      Finset.sum_le_sum (fun j _=>linePhysicalAtom_moment_bound_dot ha (by positivity) (hψ j))
    _≤2*a*Q:=by
      have hgeom:(∑ j∈Finset.range n,(1/2:ℝ)^j)≤2:=by
        calc
          _≤∑' j:ℕ,(1/2:ℝ)^j:=(summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
            (fun _ _=>by positivity)
          _=2:=by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num
      have hm:(1/2:ℝ)^m≤1:=pow_le_one₀ (by norm_num) (by norm_num)
      simp_rw [pow_add]
      calc
        _=a*Q*((1/2:ℝ)^m)*∑ j∈Finset.range n,(1/2:ℝ)^j:=by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _≤a*Q*1*2:=mul_le_mul
          (mul_le_mul_of_nonneg_left hm (by positivity)) hgeom (Finset.sum_nonneg (fun _ _=>by positivity)) (by positivity)
        _=_:=by ring

theorem lineAmplitude_measurable_dot (d:ℕ) (e:ℝ) (u:ℝ×ℝ) :
    Measurable (lineAmplitude d e u) := by
  have hd:Continuous (fun y=>(denominator (shearAxis d e) (shearAxis d (-e)) u y).det):=by
    unfold denominator pencil mix
    fun_prop
  have h:Measurable (stripAmplitude (shearAxis d e) (shearAxis d (-e)) u):=
    Real.continuous_sqrt.measurable.comp (measurable_const.div hd.measurable).norm
  unfold lineAmplitude
  exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp h)

theorem lineAmplitude_residual_L1_dot (d:ℕ) (e:ℝ) {a r C:ℝ}
    (ha:0<a) (hC:0≤C) (har:a≤r)
    (u:ℝ×ℝ) (hA:∀ t,|t|≤r→‖lineAmplitude d e u t-lineAmplitudeZeroDot‖≤C*|t|)
    {J:ℕ→ℝ} (m n:ℕ) (ψ:ℕ→ℝ→ℂ) (hψ:∀ j,StreetBump a J (ψ j)) :
    Integrable (fun t=>(lineAmplitude d e u t-lineAmplitudeZeroDot)*lineArray m n ψ t) volume ∧
    (∫ t,‖(lineAmplitude d e u t-lineAmplitudeZeroDot)*lineArray m n ψ t‖)≤
      2*C*a*lineBumpJetBound a J := by
  let R:=fun t=>(lineAmplitude d e u t-lineAmplitudeZeroDot)*lineArray m n ψ t
  have hRm:Measurable R:=((lineAmplitude_measurable_dot d e u).sub measurable_const).mul
    (lineArray_measurable_dot m n ψ hψ)
  have hQ : 0 ≤ lineBumpJetBound a J := zero_le_one.trans (lineBumpJetBound_pos_dot a J)
  have hI(j:ℕ):Integrable (fun t=>|t| * ‖linePhysicalAtom ((1/2:ℝ)^(m+j)) (ψ j) t‖) volume :=
    linePhysicalAtom_moment_integrable_dot ha (by positivity) (hψ j)
  have hB:Integrable (fun t=>|t| * ‖lineArray m n ψ t‖) volume:=by
    apply (integrable_finsetSum (Finset.range n) (fun j _=>hI j)).mono'
      (continuous_abs.measurable.mul (lineArray_measurable_dot m n ψ hψ).norm).aestronglyMeasurable
    filter_upwards with t
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_abs,abs_norm]
    simp_rw [←Finset.mul_sum]
    rw [lineArray_eq_atom_dot]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
  have hbound(t:ℝ):‖R t‖≤C*(|t| * ‖lineArray m n ψ t‖):=by
    by_cases ht:|t|≤r
    · unfold R
      rw [norm_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hA t ht) (norm_nonneg _)
    · have hz:=lineArray_support_dot ha m n ψ hψ (t:=t)
        (by linarith [lt_of_not_ge ht,le_of_lt ha])
      simp [R,hz,hC]
  have hi:Integrable R volume:=(hB.const_mul C).mono' hRm.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  refine ⟨hi,?_⟩
  calc
    _≤∫ t,C*(|t| * ‖lineArray m n ψ t‖):=integral_mono hi.norm (hB.const_mul C) hbound
    _=C*(∫ t,|t| * ‖lineArray m n ψ t‖):=integral_const_mul _ _
    _≤C*(2*a*lineBumpJetBound a J):=mul_le_mul_of_nonneg_left (lineArray_moment_bound_dot ha m n ψ hψ) hC
    _=_:=by ring

#print axioms linePhysicalAtom_norm_rescale_dot
#print axioms linePhysicalAtom_moment_bound_dot
#print axioms lineArray_eq_atom_dot
#print axioms lineArray_integrable_dot
#print axioms lineArray_support_dot
#print axioms lineArray_moment_bound_dot
#print axioms lineAmplitude_measurable_dot
#print axioms lineAmplitude_residual_L1_dot
end Wigner.SupplementLine
end
