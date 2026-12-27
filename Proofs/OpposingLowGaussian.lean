module
public import OpposingLowVectors

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

abbrev Quad := Fin 4 → ℝ

theorem smooth_weights {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : E → Quad} {p : E} (hx : ∀ j, ContDiffAt ℝ ∞ (fun x => X x j) p)
    (hy : ∀ j, ContDiffAt ℝ ∞ (fun x => Y x j) p) (i : Fin 6) :
    ContDiffAt ℝ ∞ (fun x => lowWeights (X x) (Y x) i) p := by
  have ha : ContDiffAt ℝ ∞ (fun x => squareNorm (X x)) p :=
    ContDiffAt.sum fun j _ => (hx j).pow 2
  have hb : ContDiffAt ℝ ∞ (fun x => squareNorm (Y x)) p :=
    ContDiffAt.sum fun j _ => (hy j).pow 2
  have hc : ContDiffAt ℝ ∞ (fun x => scalarProd (X x) (Y x)) p :=
    ContDiffAt.sum fun j _ => (hx j).mul (hy j)
  have hu := Complex.ofRealCLM.contDiff.contDiffAt.comp p ha
  have hv := Complex.ofRealCLM.contDiff.contDiffAt.comp p hb
  have ht := Complex.ofRealCLM.contDiff.contDiffAt.comp p hc
  fin_cases i
  · exact hu.neg
  · exact hv.neg
  · exact ht
  · exact hu.neg.mul contDiffAt_const
  · exact hv.neg.mul contDiffAt_const
  · exact ht.mul contDiffAt_const

abbrev PolarArgs := (ℝ × Plane) × (ℝ × Plane)
abbrev PolarPoint := PolarArgs × (ℝ × Plane)

def polarK (δ : ℝ) := (Icc (0:ℝ) 1 ×ˢ disk δ) ×ˢ
  (Icc (0:ℝ) 1 ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1))

def Params.polar (s : Params) : PolarArgs :=
  (((1/s.R)/s.q,s.freq),s.rho,cos s.theta,sin s.theta)

theorem Valid.polar_mem {s : Params} (h : Valid δ s) : s.polar ∈ polarK δ :=
  ⟨⟨(h.jet_point (z:=1) (by constructor <;> norm_num)).1,h.member⟩,
    ⟨h.radial.le,h.small⟩,abs_le.mp (abs_cos_le_one _),abs_le.mp (abs_sin_le_one _)⟩

def polarX (x : PolarPoint) := vecX x.2.2.2
def polarY (x : PolarPoint) := vecY x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1
def polarBase (x : PolarPoint) : LowResidualPoint := (x.1.1.1,x.1.1.2,x.2.2.1)
def polarGaussian (β : ℝ) (x : PolarPoint) :=
  Complex.exp (lowResidualExponent β (polarX x) (polarY x) (polarBase x))

theorem polar_smooth {x : PolarPoint} (hb : 0 < β) (hz : polarBase x ∈ lowResidualDomain β)
    (hu : 0 < x.2.2.2) (hw : 0 < x.2.1) :
    ContDiffAt ℝ ∞ (polarGaussian β) x := by
  have hx : ∀ j, ContDiffAt ℝ ∞ (fun p => polarX p j) x := by
    intro j
    fin_cases j
    · exact (show ContDiffAt ℝ ∞ (fun p : PolarPoint => p.2.2.2) x by fun_prop).sqrt hu.ne'
    all_goals exact contDiffAt_const
  have hy : ∀ j, ContDiffAt ℝ ∞ (fun p => polarY p j) x := by
    have hr : ContDiffAt ℝ ∞ (fun p : PolarPoint => p.1.2.1*√p.2.1) x :=
      (show ContDiffAt ℝ ∞ (fun p : PolarPoint => p.1.2.1) x by fun_prop).mul
        ((show ContDiffAt ℝ ∞ (fun p : PolarPoint => p.2.1) x by fun_prop).sqrt hw.ne')
    intro j
    fin_cases j
    · exact hr.mul (show ContDiffAt ℝ ∞ (fun p : PolarPoint => p.1.2.2.1) x by fun_prop)
    · exact hr.mul (show ContDiffAt ℝ ∞ (fun p : PolarPoint => p.1.2.2.2) x by fun_prop)
    all_goals exact contDiffAt_const
  have hp : ContDiffAt ℝ ∞ polarBase x := by unfold polarBase; fun_prop
  have hc (i : Fin 6) := ((lowResidualCoeff_smooth hb (residualIndex i)).contDiffAt
    ((lowResidualDomain_open β).mem_nhds hz)).comp x hp
  unfold polarGaussian lowResidualExponent coeffExponent
  exact (ContDiffAt.sum (fun i _ => (hc i).smul (smooth_weights hx hy i))).cexp

/-- Joint regularity in the two energy variables and z. This includes
the mixed derivatives that are invisible at fixed Cartesian vectors. -/
theorem Chart.gaussian {f : ι → Params} (h : Chart β a b c d r δ μ A)
    (hv : ∀ i, Valid δ (f i)) :
    Control (basicBox a b c d)
      (fun i => Function.uncurry (entry ((f i).gaussian β))) := by
  have hk : IsCompact (polarK δ) := (isCompact_Icc.prod (disk_compact δ)).prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hs : IsCompact (basicBox a b c d) := isCompact_Icc.prod (box.compact _ _ _ _)
  refine sections (v:=fun i => (f i).polar) (f:=polarGaussian β) hs hk ?_ (fun i => (hv i).polar_mem)
  intro x hx
  have ht : x.2.2.1 ∈ times := h.panel.inside (collar.inside h.panel.margin hx.2.2.1)
  apply polar_smooth (zero_lt_one.trans_le h.band.base)
  · exact h.band.domain ⟨hx.1.1.2,ht⟩
  · exact (h.panel.margin.trans h.panel.right).trans_le hx.2.2.2.1
  · exact (h.panel.margin.trans h.panel.left).trans_le hx.2.1.1

end Flandrin.OpposingTemporal.Stationary.Low
