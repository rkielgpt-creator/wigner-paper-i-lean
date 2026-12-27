module
public import OpposingLowUniformSourcePacketDot
public import OpposingWideIBP
public import WignerOpposingSeparatedScalarSmoothDot

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

abbrev Position := ℝ × ℝ × ℝ × ℝ × ℝ
abbrev Args := Plane × Position
abbrev Point := Args × ℝ

def coord (p : Point) : BandPoint :=
  ((p.1.2.1 * p.1.1.1,p.1.2.1 * p.1.1.2),p.2)

/-- Smooth quotient (a−z/4)/ρ² with q and γ measured in units of ρ. -/
def correction (β : ℝ) (p : Point) : ℝ :=
  let q := p.1.1.1
  let g := p.1.1.2
  let z := p.2
  (- (z*β)) * (q*z*(q*z+2*g)/(lowRoot β (coord p)+1)+q*z*g+2*g^2) /
    (4*lowDen β (coord p))

def dz (f : Point → ℝ) (p : Point) := fderiv ℝ f p (0,1)

def slope (β : ℝ) (p : Point) : ℝ :=
  p.1.2.2.2.2.1/4 - p.1.2.2.2.2.2 *
    (dz (correction β) p*p.1.2.2.1 + bandDz (lowC β) (coord p)*p.1.2.2.2.1)

def good (β : ℝ) := {p : Point | coord p ∈ normalizedDomain β ∧ slope β p ≠ 0}

variable {β : ℝ} {p : Point}

theorem coord_smooth : ContDiff ℝ ∞ coord := by
  unfold coord
  fun_prop

theorem correction_smooth (hp : coord p ∈ normalizedDomain β) :
    ContDiffAt ℝ ∞ (correction β) p := by
  have hroot : ContDiffAt ℝ ∞ (fun x => lowRoot β (coord x)) p := by
    unfold lowRoot
    apply ContDiffAt.sqrt (f:=fun x => lowRad β (coord x)) _ hp.2.1.ne'
    unfold lowRad coord
    fun_prop
  have hden : ContDiffAt ℝ ∞ (fun x => lowDen β (coord x)) p := by
    unfold lowDen
    exact (hroot.add contDiffAt_const).add (by unfold coord; fun_prop)
  unfold correction
  apply ContDiffAt.div _ (contDiffAt_const.mul hden)
      (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hp.2.2.1.ne')
  exact ContDiffAt.mul (by fun_prop) (ContDiffAt.add (ContDiffAt.add
    (ContDiffAt.div (by fun_prop) (hroot.add contDiffAt_const)
      (show lowRoot β (coord p)+1 ≠ 0 by unfold lowRoot; positivity)) (by fun_prop)) (by fun_prop))

theorem slope_smooth (hb : 0 < β) (hp : coord p ∈ normalizedDomain β) :
    ContDiffAt ℝ ∞ (slope β) p := by
  have hf : ContDiffAt ℝ ∞ (dz (correction β)) p :=
    ((correction_smooth hp).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hc : ContDiffAt ℝ ∞ (bandDz (lowC β)) (coord p) :=
    (((lowC_smooth hb).contDiffAt ((normalizedDomain_open β).mem_nhds hp)).fderiv_right
      (by simp)).clm_apply contDiffAt_const
  unfold slope
  exact ContDiffAt.sub (by fun_prop) (ContDiffAt.mul (by fun_prop) (ContDiffAt.add
    (hf.mul (by fun_prop)) ((hc.comp p coord_smooth.contDiffAt).mul (by fun_prop))))

theorem good_open (hb : 0 < β) : IsOpen (good β) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  exact inter_mem ((normalizedDomain_open β).preimage coord_smooth.continuous |>.mem_nhds hp.1)
    ((slope_smooth hb hp.1).continuousAt.eventually_ne hp.2)

theorem dz_deriv {f : Point → ℝ} (hf : ContDiffAt ℝ ∞ f p) :
    HasDerivAt (fun z => f (p.1,z)) (dz f p) p.2 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

theorem correction_eq (hp : coord p ∈ normalizedDomain β) :
    lowA β (coord p) = p.2/4 + p.1.2.1^2 * correction β p := by
  have hd := hp.2.2.1.ne'
  have hr : 0 < lowRoot β (coord p) + 1 := by unfold lowRoot; positivity
  have hs : (lowRoot β (coord p))^2 = lowRad β (coord p) := sq_sqrt hp.2.1.le
  unfold correction lowA
  dsimp only
  field_simp
  unfold lowDen
  unfold lowRad at hs
  simp only [coord] at hs ⊢
  ring_nf at hs ⊢
  linear_combination -2*p.2 * hs

#print axioms correction_smooth
#print axioms slope_smooth
#print axioms good_open
#print axioms dz_deriv
#print axioms correction_eq

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
