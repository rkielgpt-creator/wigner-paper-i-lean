module
public import OpposingWideEndpoint
public import OpposingExtKernel

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Ext
open Real Set MeasureTheory Flandrin.OpposingCutoff.Small
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped Real ContDiff

/-! Centered detuning variable u=(t−T₀)/q, so the deletion of the
central tube is constant along the differentiated z coordinate. -/
abbrev Vars := ℝ × ℝ × ℝ
abbrev Geom := ℝ × ℝ × ℝ × ℝ
abbrev Chart := (Vars × Geom) × ℝ
abbrev band := Icc (3/8:ℝ) 3

def move (b : ℝ) (v : Vars) (z : ℝ) := v.2.2 + Wide.drift b v.1 z
def quadP (q : ℝ) (g : Geom) :=
  g.2.1 + q^2*g.2.2.1 + 2*q*g.2.2.2
def quadB (q k : ℝ) (g : Geom) :=
  (k/2)^2*quadP q g + 4*g.2.2.1 + 2*k*(g.2.2.2 + q*g.2.2.1)
def quadTerm (b : ℝ) (v : Vars) (g : Geom) (z : ℝ) :=
  quadB v.1 (move b v z) g / (4*b) * Wide.reciprocal (1/8) (v.2.1^2 + z^2)

def phase (b : ℝ) (r : Chart) :=
  r.2 * (r.1.2.1 - quadP r.1.1.1 r.1.2/4 + quadTerm b r.1.1 r.1.2 r.2)

def attenuation (b : ℝ) (r : Chart) : ℂ :=
  ((-quadP r.1.1.1 r.1.2/4 - quadTerm b r.1.1 r.1.2 r.2) : ℝ)

def slope (b : ℝ) (r : Chart) : ℝ := deriv (fun t => phase b (r.1,t)) r.2

theorem move_smooth {b : ℝ} (hb : 1 ≤ b) :
    ContDiff ℝ ∞ (fun r : Vars × ℝ => move b r.1 r.2) := by
  have ht := (Wide.center_smooth hb).comp
    (show ContDiff ℝ ∞ (fun r : Vars × ℝ => r.1.1*r.2) by fun_prop)
  have hn (r : Vars × ℝ) : center b (r.1.1*r.2)+2 ≠ 0 := by unfold center; positivity
  unfold move Wide.drift
  exact ContDiff.add (by fun_prop) (ContDiff.div (by fun_prop) (ht.add contDiff_const) hn)

theorem term_smooth {b : ℝ} (hb : 1 ≤ b) :
    ContDiff ℝ ∞ (fun r : Chart => quadTerm b r.1.1 r.1.2 r.2) := by
  have hm : ContDiff ℝ ∞ (fun r : Chart => move b r.1.1 r.2) :=
    (move_smooth hb).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hi := (Wide.reciprocal_smooth (1/8)).comp
    (show ContDiff ℝ ∞ (fun r : Chart => r.1.1.2.1^2+r.2^2) by fun_prop)
  unfold quadTerm quadB quadP
  exact ContDiff.mul (by fun_prop) hi

theorem phase_smooth {b : ℝ} (hb : 1 ≤ b) : ContDiff ℝ ∞ (phase b) := by
  unfold phase quadP
  exact ContDiff.mul contDiff_snd (ContDiff.add (by fun_prop) (term_smooth hb))

theorem attenuation_smooth {b : ℝ} (hb : 1 ≤ b) : ContDiff ℝ ∞ (attenuation b) := by
  unfold attenuation quadP
  exact Complex.ofRealCLM.contDiff.comp (ContDiff.sub (by fun_prop) (term_smooth hb))

theorem phase_derivative {b : ℝ} (hb : 1 ≤ b) (r : Chart) :
    HasDerivAt (fun t => phase b (r.1,t)) (slope b r) r.2 :=
  (((phase_smooth hb).comp (contDiff_const.prodMk contDiff_id)).differentiable
     (by simp) _).hasDerivAt

theorem slope_smooth {b : ℝ} (hb : 1 ≤ b) : ContDiff ℝ ∞ (slope b) := by
  have h (p : Chart) : slope b p = fderiv ℝ (phase b) p (0,1) := by
    exact (((phase_smooth hb).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
        (f:=fun t => (p.1,t)) p.2
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv
  rw [show slope b = _ from funext h]
  exact ((phase_smooth hb).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

#print axioms move_smooth
#print axioms term_smooth
#print axioms phase_smooth
#print axioms attenuation_smooth
#print axioms phase_derivative
#print axioms slope_smooth
end Wigner.Opposing.Tube.Ext
