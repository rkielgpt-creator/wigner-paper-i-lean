module
public import WignerSupplementGeneralStreetInnerAmplitudeDot
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-! Actual reserve comparison as translation by a path starting at
identity. The conjugation is by the three frozen outside factors,
not by the independently integrated inner word. A bounded continuous
group test is also extended on an actual compact chart image by
ordinary real Tietze extension of its real and imaginary parts.
No uniformly conditioned ambient inverse or smooth matrix coefficient
is required. -/
noncomputable section
namespace Wigner.SupplementPV
open WignerPaperISteinStreet Flandrin.Graph MeasureTheory Set Metric Complex
open scoped ENNReal BigOperators

section Group
variable {G : Type*} [Group G]

/-- Actual left translating factor B⁻¹ A(0)⁻¹ A(s t) B. -/
def generalStreetReserveMotionDot (A : ℝ→GeneralStreetSpaceDot G)
    (B : GeneralStreetSpaceDot G) (t s : ℝ) : GeneralStreetSpaceDot G :=
  generalStreetGroupMulDot (generalStreetGroupInvDot B)
    (generalStreetGroupMulDot
      (generalStreetGroupMulDot (generalStreetGroupInvDot (A 0)) (A (s*t))) B)

theorem generalStreetReserveMotion_zero_dot (A : ℝ→GeneralStreetSpaceDot G)
    (B : GeneralStreetSpaceDot G) (t : ℝ) :
    generalStreetReserveMotionDot A B t 0 = generalStreetGroupOneDot := by
  simp only [generalStreetReserveMotionDot,zero_mul,generalStreetGroup_invMul_dot,
    generalStreetGroup_oneMul_dot]

/-- Exact product identity for the actual shifted bounded test.
All central additions, inverse signs and ordered group products
are retained. -/
theorem generalStreetReserveMotion_test_dot (A : ℝ→GeneralStreetSpaceDot G)
    (B : GeneralStreetSpaceDot G) (t s : ℝ) (W : GeneralStreetSpaceDot G) :
    generalStreetGroupMulDot (generalStreetGroupMulDot (A 0) B)
      (generalStreetGroupMulDot (generalStreetReserveMotionDot A B t s) W) =
      generalStreetGroupMulDot (A (s*t)) (generalStreetGroupMulDot B W) := by
  apply Prod.ext
  · simp only [generalStreetReserveMotionDot,generalStreetGroupMulDot,generalStreetGroupInvDot]
    group
  · simp only [generalStreetReserveMotionDot,generalStreetGroupMulDot,generalStreetGroupInvDot]
    abel

def generalStreetReserveShiftedTestDot (A : ℝ→GeneralStreetSpaceDot G)
    (B : GeneralStreetSpaceDot G) (f : GeneralStreetSpaceDot G→ℂ)
    (W : GeneralStreetSpaceDot G) : ℂ :=
  f (generalStreetGroupMulDot (generalStreetGroupMulDot (A 0) B) W)

theorem generalStreetReserveShiftedTest_bound_dot (A : ℝ→GeneralStreetSpaceDot G)
    (B : GeneralStreetSpaceDot G) {f : GeneralStreetSpaceDot G→ℂ} {M : ℝ}
    (hfB : ∀ a,‖f a‖≤M) (W : GeneralStreetSpaceDot G) :
    ‖generalStreetReserveShiftedTestDot A B f W‖≤M := hfB _

end Group

section Continuity
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem generalStreetReserveShiftedTest_continuous_dot (A : ℝ→GeneralStreetSpaceDot G)
    (B : GeneralStreetSpaceDot G) {f : GeneralStreetSpaceDot G→ℂ}
    (hf : Continuous f) : Continuous (generalStreetReserveShiftedTestDot A B f) := by
  unfold generalStreetReserveShiftedTestDot generalStreetGroupMulDot
  exact hf.comp ((continuous_const.mul continuous_fst).prodMk (continuous_const.add continuous_snd))

variable (g : ℝ×ℝ→G) (r : ℝ) (ψ χ : MaskIndex→ℝ→ℂ) (i j : MaskIndex)
  (flip : Bool) (N : ℕ) (axis : Bool) (z : ReservedOtherParamDot) (t : ℝ)

def generalStreetActualReserveMotionDot (s : ℝ) : GeneralStreetSpaceDot G :=
  generalStreetReserveMotionDot (generalStreetReserveAtomDot g r i flip axis z.2)
    (generalStreetReserveSuffixDot g r i j flip z.1) t s

def generalStreetActualShiftedTestDot (f : GeneralStreetSpaceDot G→ℂ) : GeneralStreetSpaceDot G→ℂ :=
  generalStreetReserveShiftedTestDot (generalStreetReserveAtomDot g r i flip axis z.2)
    (generalStreetReserveSuffixDot g r i j flip z.1) f

omit [TopologicalSpace G] [IsTopologicalGroup G]

theorem generalStreetActualReserveMotion_zero_dot :
    generalStreetActualReserveMotionDot g r i j flip axis z t 0 = generalStreetGroupOneDot :=
  generalStreetReserveMotion_zero_dot _ _ _

/-- Exact equality of the actual inner coefficient along the
reserve path, before applying any translation/TV estimate. -/
theorem generalStreetReserveInnerCoeff_motion_dot (f : GeneralStreetSpaceDot G→ℂ) (s : ℝ) :
    generalStreetReserveInnerCoeffDot g r ψ χ i j flip N axis f z (s*t) =
      ∫ q : GeneralStreetInnerParamDot N,
        generalStreetInnerWeightDot r ψ χ i j flip N q *
          generalStreetActualShiftedTestDot g r i j flip axis z f
            (generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t s)
              (generalStreetInnerWordDot g r i j flip N q)) := by
  unfold generalStreetReserveInnerCoeffDot
  apply integral_congr_ae
  filter_upwards with q
  rw [generalStreetActualShiftedTestDot,generalStreetReserveShiftedTestDot,
    generalStreetActualReserveMotionDot,generalStreetReserveMotion_test_dot]

end Continuity

section BoundedTest
variable {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]

/-- Extend a genuine bounded continuous complex-valued function
from a closed subset. Real and imaginary parts both extend in
the fixed interval [-M,M]; consequently the extended complex
norm is at most 2M. No bound on derivatives or ambient chart
condition numbers is assumed. -/
theorem generalStreet_bounded_closed_test_extension_dot {K : Set Z} (hK : IsClosed K)
    (f : C(K,ℂ)) {M : ℝ} (hM : 0≤M) (hfB : ∀ x,‖f x‖≤M) :
    ∃ F : Z→ℂ, Continuous F ∧ (∀ z,‖F z‖≤2*M) ∧ ∀ x : K,F x=f x := by
  let fr : C(K,ℝ) := ⟨fun x=>(f x).re,Complex.continuous_re.comp f.continuous⟩
  let fi : C(K,ℝ) := ⟨fun x=>(f x).im,Complex.continuous_im.comp f.continuous⟩
  have hne : (Icc (-M) M).Nonempty := ⟨0,by constructor <;> linarith⟩
  obtain ⟨gr,hgr,hre⟩ := fr.exists_restrict_eq_forall_mem_of_closed
    (t:=Icc (-M) M) (fun x=>abs_le.mp ((Complex.abs_re_le_norm (f x)).trans (hfB x))) hne hK
  obtain ⟨gi,hgi,hie⟩ := fi.exists_restrict_eq_forall_mem_of_closed
    (t:=Icc (-M) M) (fun x=>abs_le.mp ((Complex.abs_im_le_norm (f x)).trans (hfB x))) hne hK
  let F := fun z : Z => (gr z:ℂ)+(gi z:ℂ)*Complex.I
  refine ⟨F,?_,?_,?_⟩
  · exact (Complex.continuous_ofReal.comp gr.continuous).add
      ((Complex.continuous_ofReal.comp gi.continuous).mul continuous_const)
  · intro z
    calc
      ‖F z‖ ≤ ‖(gr z:ℂ)‖+‖(gi z:ℂ)*Complex.I‖ := norm_add_le _ _
      _ = |gr z|+|gi z| := by rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
          Real.norm_eq_abs,Real.norm_eq_abs]
      _ ≤ M+M := add_le_add (abs_le.mpr (hgr z)) (abs_le.mpr (hgi z))
      _ = 2*M := by ring
  · intro x
    have hr := congrArg (fun G : C(K,ℝ)=>G x) hre
    have hi := congrArg (fun G : C(K,ℝ)=>G x) hie
    change gr x=(f x).re at hr
    change gi x=(f x).im at hi
    change (gr x:ℂ)+(gi x:ℂ)*Complex.I=f x
    rw [hr,hi,Complex.re_add_im]

end BoundedTest

#print axioms generalStreetReserveMotion_zero_dot
#print axioms generalStreetReserveMotion_test_dot
#print axioms generalStreetReserveShiftedTest_bound_dot
#print axioms generalStreetReserveShiftedTest_continuous_dot
#print axioms generalStreetActualReserveMotion_zero_dot
#print axioms generalStreetReserveInnerCoeff_motion_dot
#print axioms generalStreet_bounded_closed_test_extension_dot
end Wigner.SupplementPV
