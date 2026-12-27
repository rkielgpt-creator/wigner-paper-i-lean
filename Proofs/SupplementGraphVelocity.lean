module
public import SupplementGraphDerivative

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {P Q : Mat d} {x y : ℝ}

theorem single_strong (hp : P.IsSymm) (hq : Q.IsSymm) (h : good P Q y x) :
    StrongAt (single P Q y) x :=
  strong_of_coeff fun z w => (single_packet_deriv hp hq h z w).continuousAt

theorem StrongAt.joint {U : ℝ → Lift d} (h : StrongAt U x) (v : PhysicalH d) :
    ContinuousAt (fun p : PhysicalH d × ℝ => U p.2 p.1) (v,x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hv := tendsto_iff_dist_tendsto_zero.mp
    ((h v).comp (f := fun p : PhysicalH d × ℝ => p.2) (x := (v,x)) continuousAt_snd)
  have hw : Tendsto (fun p : PhysicalH d × ℝ => dist p.1 v) (𝓝 (v,x)) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp continuousAt_fst
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun p => dist p.1 v + dist (U p.2 v) (U x v))
  · intro p
    exact (dist_triangle _ (U p.2 v) _).trans_eq (by rw [(U p.2).isometry.dist_eq])
  simpa using hw.add hv

def path (hd : 0 < d) (P Q : Mat d) (y : ℝ) : Curve d :=
  fun t => (single P Q y t).toContinuousLinearEquiv.toContinuousLinearMap.comp (emb hd)

def velocity (hd : 0 < d) (P Q : Mat d) (y : ℝ) : Curve d :=
  fun t => (single P Q y t).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (I • ((syn d).comp (phi hd (rotate (coeffG P Q t y)))) + (correction P Q y t:ℂ) • emb hd)

theorem velocity_apply (hd : 0 < d) (P Q : Mat d) (y x : ℝ) (v : FockH d) :
    velocity hd P Q y x v =
    I • single P Q y x (symbol hd (coeffG P Q x y) v) +
      (correction P Q y x:ℂ) • single P Q y x (embed hd v) := by
  rw [←map_smul (single P Q y x) I,←map_smul (single P Q y x) (correction P Q y x:ℂ),←map_add]
  rfl

theorem velocity_joint (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm) (h : good P Q y x) :
    JointAt (velocity hd P Q y) x := by
  intro v
  let e := (v,x)
  have hw : ContinuousAt (fun p : FockH d × ℝ => coeffG P Q p.2 y) e :=
    (body_cont h).comp (f := Prod.snd) (x := e) continuousAt_snd
  have hv := ((symbol hd).continuous_of_finiteDimensional.continuousAt.comp hw).clm_apply
    (continuousAt_fst (p := e))
  have hu := (single_strong hp hq h).joint (symbol hd (coeffG P Q x y) v)
  have ht := hu.comp_of_eq (hv.prodMk continuousAt_snd) rfl
  have hw' := (embed hd).continuous.continuousAt.comp (f := Prod.fst)
    (x := e) continuousAt_fst
  have ht' := ((single_strong hp hq h).joint (embed hd v)).comp_of_eq
    (hw'.prodMk continuousAt_snd) rfl
  have hg := continuous_ofReal.continuousAt.comp
    ((correction_cont hp hq h).comp (f := Prod.snd) (x := e) continuousAt_snd)
  simp only [velocity_apply]
  exact ((continuousAt_const (y := I)).smul ht).add (hg.smul ht')

theorem single_with_drift (hd : 0 < d) (hp : P.IsSymm) (hq : Q.IsSymm)
    (h : good P Q y x) (v : FockH d) :
    HasDerivAt (fun t => single P Q y t (embed hd v))
      (I • single P Q y x (symbol hd (coeffG P Q x y) v) +
        (correction P Q y x:ℂ) • single P Q y x (embed hd v)) x := by
  rw [←velocity_apply]
  apply core_derivative (F := path hd P Q y) (D := velocity hd P Q y) hd _ v
  filter_upwards [good_near h] with t ht
  refine ⟨fun z w => ?_,velocity_joint hd hp hq ht⟩
  rw [velocity_apply]
  exact weak_body hd hp hq ht z w

#print axioms single_with_drift
end Flandrin.Graph
