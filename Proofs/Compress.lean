module
public import DiagLp
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
namespace Flandrin
open Complex ContinuousLinearMap
open scoped ComplexInnerProductSpace
noncomputable section
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def compressDiag (T:H→ₗᵢ[ℂ]CoeffH ι) (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C) : H→L[ℂ]H :=
  (adjoint T.toContinuousLinearMap).comp ((diagOperator m C hC hb).comp T.toContinuousLinearMap)
theorem adjoint_isometry_contraction (T:H→ₗᵢ[ℂ]CoeffH ι) (v:CoeffH ι) :
    ‖adjoint T.toContinuousLinearMap v‖≤‖v‖ := by
  have h : ‖adjoint T.toContinuousLinearMap‖ ≤ 1 := (adjoint.norm_map _).le.trans T.norm_toContinuousLinearMap_le
  simpa using (adjoint T.toContinuousLinearMap).le_of_opNorm_le h v
theorem compress_bound (T:H→ₗᵢ[ℂ]CoeffH ι) (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C) :
    ‖compressDiag T m C hC hb‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  exact (adjoint_isometry_contraction T _).trans ((diag_norm_bound m C hC hb (T x)).trans_eq (by rw [T.norm_map]))
theorem compress_vacuum (T:H→ₗᵢ[ℂ]CoeffH ι) (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C)
    (j:ι) (hm:m j=C) (v:H) (hv:∀i,i≠j → T v i=0) :
    compressDiag T m C hC hb v = (C:ℂ)•v := by
  have hD : diagOperator m C hC hb (T v)=(C:ℂ)•T v := by
    ext i
    change (m i:ℂ)*T v i=(C:ℂ)*T v i
    by_cases he:i=j
    · subst i; rw [hm]
    · rw [hv i he]; simp
  have hA := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T.toContinuousLinearMap).mp T.norm_map
  change (adjoint T.toContinuousLinearMap) (diagOperator m C hC hb (T v))=_
  rw [hD,map_smul]
  have ht := DFunLike.congr_fun hA v
  exact congrArg (fun x:H=>(C:ℂ)•x) ht
theorem compress_norm (T:H→ₗᵢ[ℂ]CoeffH ι) (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C)
    (j:ι) (hm:m j=C) (v:H) (hn:v≠0) (hv:∀i,i≠j → T v i=0) :
    ‖compressDiag T m C hC hb‖=C := by
  apply le_antisymm (compress_bound T m C hC hb)
  have h := (compressDiag T m C hC hb).le_opNorm v
  rw [compress_vacuum T m C hC hb j hm v hv,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hn)).mp h
theorem compress_unique (T:H→ₗᵢ[ℂ]CoeffH ι) (m:ι→ℝ) (C:ℝ) (hC:0≤C) (hb:∀i,|m i|≤C)
    (j:ι) (hs:∀i,i≠j → |m i|<C) (v:H) (hv:∀i,i≠j → T v i=0) (h0:T v j≠0)
    (x:H) (hx:‖compressDiag T m C hC hb x‖=C*‖x‖) : ∃c:ℂ,x=c•v := by
  have hδ (i:ι) (hi:i≠j) : T x i=0 := by
    by_contra hn
    have hh := (adjoint_isometry_contraction T (diagOperator m C hC hb (T x))).trans_lt
      (diag_norm_strict m C hC hb (T x) i (hs i hi) hn)
    change ‖compressDiag T m C hC hb x‖ < C*‖T x‖ at hh
    rw [hx,T.norm_map] at hh
    exact lt_irrefl _ hh
  use T x j / T v j
  apply T.injective
  rw [map_smul]
  ext i
  change T x i=(T x j/T v j)*T v i
  by_cases h:i=j
  · subst i; field_simp [h0]
  · rw [hδ i h,hv i h,mul_zero]
#print axioms compress_norm
#print axioms compress_unique
end
end Flandrin
