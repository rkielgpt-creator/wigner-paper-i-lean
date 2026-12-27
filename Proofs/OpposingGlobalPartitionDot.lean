module
public import OpposingGlobalTubeMajorantDot
public import OpposingGlobalPhysicalTubeDot
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

/-! Global exact angular tube / off-tube / axes / exterior partition.
The narrow axis cutoffs can be chosen independently of the larger
small-square cutoff, exactly as in Supplement §5.2. No local PV or
oscillatory estimate is proved here. The exterior remainder is an
actual [0,1] multiplier, vanishing near each coordinate axis. -/
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Set Filter
open Wigner.Opposing.Tube
open scoped Topology

def centeredBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) :=
  ⟨r/2,r,by positivity,by linarith⟩

theorem centeredBump_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ centeredBump r hr x := (centeredBump r hr).nonneg

theorem centeredBump_le_one {r : ℝ} (hr : 0 < r) (x : ℝ) :
    centeredBump r hr x ≤ 1 := (centeredBump r hr).le_one

theorem centeredBump_even {r : ℝ} (hr : 0 < r) (x : ℝ) :
    centeredBump r hr (-x) = centeredBump r hr x := (centeredBump r hr).neg x

theorem centeredBump_continuous {r : ℝ} (hr : 0 < r) :
    Continuous (centeredBump r hr : ℝ → ℝ) := (centeredBump r hr).continuous

theorem centeredBump_one {r : ℝ} (hr : 0 < r) (x : ℝ) (hx : |x|≤r/2) :
    centeredBump r hr x = 1 := by
  apply (centeredBump r hr).one_of_mem_closedBall
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,centeredBump] using hx

theorem centeredBump_zero {r : ℝ} (hr : 0 < r) (x : ℝ) (hx : r≤|x|) :
    centeredBump r hr x = 0 := by
  apply (centeredBump r hr).zero_of_le_dist
  simpa only [centeredBump,Real.dist_eq,sub_zero] using hx

theorem centeredBump_nested {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (hwn : narrow ≤ wide/2) (x : ℝ) :
    centeredBump narrow hn x ≤ centeredBump wide hw x := by
  by_cases hx : narrow≤|x|
  · rw [centeredBump_zero hn x hx]
    exact centeredBump_nonneg hw x
  · rw [centeredBump_one hw x ((le_of_not_ge hx).trans hwn)]
    exact centeredBump_le_one hn x

def angularAxisX (ε : ℝ) (p : ℝ × ℝ) : ℝ := (p.1+p.2/ε)/2
def angularAxisY (ε : ℝ) (p : ℝ × ℝ) : ℝ := (p.1-p.2/ε)/2

theorem angularAxes_inverse {ε : ℝ} (hε : ε≠0) (p : ℝ × ℝ) :
    angularAxisX ε p+angularAxisY ε p=p.1 ∧
      ε*(angularAxisX ε p-angularAxisY ε p)=p.2 := by
  unfold angularAxisX angularAxisY
  constructor
  · ring
  · field_simp [hε] <;> ring

theorem angularAxisX_continuous (ε : ℝ) : Continuous (angularAxisX ε) := by
  unfold angularAxisX; fun_prop

theorem angularAxisY_continuous (ε : ℝ) : Continuous (angularAxisY ε) := by
  unfold angularAxisY; fun_prop

def globalTubeMask (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) : ℝ :=
  centeredBump δ hδ (tubeCoordinate ε p)

def globalOffTubeMask (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) : ℝ :=
  1-globalTubeMask ε hδ p

def smallSquareMask (ε : ℝ) {wide : ℝ} (hw : 0 < wide) (p : ℝ × ℝ) : ℝ :=
  centeredBump wide hw (angularAxisX ε p)*centeredBump wide hw (angularAxisY ε p)

def residualXMask (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) : ℝ :=
  (1-centeredBump wide hw (angularAxisX ε p))*centeredBump narrow hn (angularAxisY ε p)

def residualYMask (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) : ℝ :=
  centeredBump narrow hn (angularAxisX ε p)*(1-centeredBump wide hw (angularAxisY ε p))

def exteriorResidualMask (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) : ℝ :=
  1-smallSquareMask ε hw p-residualXMask ε hw hn p-residualYMask ε hw hn p

theorem tubeMask_bounds (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    0 ≤ globalTubeMask ε hδ p ∧ globalTubeMask ε hδ p ≤ 1 :=
  ⟨centeredBump_nonneg hδ _,centeredBump_le_one hδ _⟩

theorem offTubeMask_bounds (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    0 ≤ globalOffTubeMask ε hδ p ∧ globalOffTubeMask ε hδ p ≤ 1 := by
  unfold globalOffTubeMask
  constructor <;> linarith [(tubeMask_bounds ε hδ p).1,(tubeMask_bounds ε hδ p).2]

theorem tubeMask_off_zero (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ)
    (hp : |tubeCoordinate ε p|≤δ/2) :
    globalOffTubeMask ε hδ p=0 := by
  unfold globalOffTubeMask globalTubeMask
  rw [centeredBump_one hδ _ hp]
  norm_num

theorem tubeMask_support (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ)
    (hp : δ≤|tubeCoordinate ε p|) : globalTubeMask ε hδ p=0 :=
  centeredBump_zero hδ _ hp

theorem globalTubeMask_continuous (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (globalTubeMask ε hδ) :=
  (centeredBump_continuous hδ).comp (tubeCoordinate_continuous ε)

theorem globalOffTubeMask_continuous (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (globalOffTubeMask ε hδ) :=
  continuous_const.sub (globalTubeMask_continuous ε hδ)

theorem smallSquareMask_bounds (ε : ℝ) {wide : ℝ} (hw : 0 < wide) (p : ℝ × ℝ) :
    0 ≤ smallSquareMask ε hw p ∧ smallSquareMask ε hw p ≤ 1 := by
  unfold smallSquareMask
  exact ⟨mul_nonneg (centeredBump_nonneg hw _) (centeredBump_nonneg hw _),
    mul_le_one₀ (centeredBump_le_one hw _) (centeredBump_nonneg hw _) (centeredBump_le_one hw _)⟩

theorem residualXMask_bounds (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) : 0 ≤ residualXMask ε hw hn p ∧ residualXMask ε hw hn p ≤ 1 := by
  unfold residualXMask
  have h₁ := centeredBump_nonneg hw (angularAxisX ε p)
  have h₂ := centeredBump_le_one hw (angularAxisX ε p)
  exact ⟨mul_nonneg (sub_nonneg.mpr h₂) (centeredBump_nonneg hn _),
    mul_le_one₀ (by linarith) (centeredBump_nonneg hn _) (centeredBump_le_one hn _)⟩

theorem residualYMask_bounds (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (p : ℝ × ℝ) : 0 ≤ residualYMask ε hw hn p ∧ residualYMask ε hw hn p ≤ 1 := by
  unfold residualYMask
  have h₁ := centeredBump_nonneg hw (angularAxisY ε p)
  have h₂ := centeredBump_le_one hw (angularAxisY ε p)
  exact ⟨mul_nonneg (centeredBump_nonneg hn _) (sub_nonneg.mpr h₂),
    mul_le_one₀ (centeredBump_le_one hn _) (sub_nonneg.mpr h₂) (by linarith)⟩

theorem exteriorResidualMask_bounds (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (hwn : narrow≤wide/2) (p : ℝ × ℝ) :
    0 ≤ exteriorResidualMask ε hw hn p ∧ exteriorResidualMask ε hw hn p ≤ 1 := by
  have hs := (smallSquareMask_bounds ε hw p).1
  have hx := (residualXMask_bounds ε hw hn p).1
  have hy := (residualYMask_bounds ε hw hn p).1
  refine ⟨?_,by unfold exteriorResidualMask; linarith⟩
  let wx := centeredBump wide hw (angularAxisX ε p)
  let wy := centeredBump wide hw (angularAxisY ε p)
  let nx := centeredBump narrow hn (angularAxisX ε p)
  let ny := centeredBump narrow hn (angularAxisY ε p)
  have hnx : nx≤wx := centeredBump_nested hw hn hwn _
  have hny : ny≤wy := centeredBump_nested hw hn hwn _
  have hwx : wx≤1 := centeredBump_le_one hw _
  have hwy : wy≤1 := centeredBump_le_one hw _
  have hnx1 : nx≤1 := centeredBump_le_one hn _
  have hny1 : ny≤1 := centeredBump_le_one hn _
  have hmul : (wx-nx)*(wy-ny) ≤ (1-nx)*(1-ny) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  change 0 ≤ 1-wx*wy-(1-wx)*ny-nx*(1-wy)
  have he : 1-wx*wy-(1-wx)*ny-nx*(1-wy) =
      (1-nx)*(1-ny)-(wx-nx)*(wy-ny) := by ring
  rw [he]
  exact sub_nonneg.mpr hmul

theorem exterior_axisX_zero (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (hwn : narrow≤wide/2) (p : ℝ × ℝ) (hp : |angularAxisX ε p|≤narrow/2) :
    exteriorResidualMask ε hw hn p=0 := by
  have hx : |angularAxisX ε p|≤wide/2 := by linarith
  unfold exteriorResidualMask smallSquareMask residualXMask residualYMask
  rw [centeredBump_one hn _ hp,centeredBump_one hw _ hx]
  ring

theorem exterior_axisY_zero (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow)
    (hwn : narrow≤wide/2) (p : ℝ × ℝ) (hp : |angularAxisY ε p|≤narrow/2) :
    exteriorResidualMask ε hw hn p=0 := by
  have hy : |angularAxisY ε p|≤wide/2 := by linarith
  unfold exteriorResidualMask smallSquareMask residualXMask residualYMask
  rw [centeredBump_one hn _ hp,centeredBump_one hw _ hy]
  ring

theorem smallSquareMask_continuous (ε : ℝ) {wide : ℝ} (hw : 0 < wide) :
    Continuous (smallSquareMask ε hw) :=
  ((centeredBump_continuous hw).comp (angularAxisX_continuous ε)).mul
    ((centeredBump_continuous hw).comp (angularAxisY_continuous ε))

theorem residualXMask_continuous (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow) :
    Continuous (residualXMask ε hw hn) :=
  (continuous_const.sub ((centeredBump_continuous hw).comp (angularAxisX_continuous ε))).mul
    ((centeredBump_continuous hn).comp (angularAxisY_continuous ε))

theorem residualYMask_continuous (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow) :
    Continuous (residualYMask ε hw hn) :=
  ((centeredBump_continuous hn).comp (angularAxisX_continuous ε)).mul
    (continuous_const.sub ((centeredBump_continuous hw).comp (angularAxisY_continuous ε)))

theorem exteriorResidualMask_continuous (ε : ℝ) {wide narrow : ℝ} (hw : 0 < wide) (hn : 0 < narrow) :
    Continuous (exteriorResidualMask ε hw hn) :=
  (((continuous_const.sub (smallSquareMask_continuous ε hw)).sub
    (residualXMask_continuous ε hw hn)).sub (residualYMask_continuous ε hw hn))

/-- Exact partition; all off-tube pieces retain the same actual tube
complement multiplier. The exterior estimate only needs the support
conditions proved separately above. -/
theorem global_partition (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ)
    (hw : 0 < wide) (hn : 0 < narrow) (p : ℝ × ℝ) :
    globalTubeMask ε hδ p+
      globalOffTubeMask ε hδ p*smallSquareMask ε hw p+
      globalOffTubeMask ε hδ p*residualXMask ε hw hn p+
      globalOffTubeMask ε hδ p*residualYMask ε hw hn p+
      globalOffTubeMask ε hδ p*exteriorResidualMask ε hw hn p = 1 := by
  unfold globalOffTubeMask exteriorResidualMask
  ring

/-- Exterior multiplier is supported strictly away from the interior
tube and either smaller axis strip. This is the exact seam consumed by
the separately author-owned absolute exterior estimate. -/
theorem exterior_with_offTube_support (ε : ℝ) {δ wide narrow : ℝ} (hδ : 0 < δ)
    (hw : 0 < wide) (hn : 0 < narrow) (hwn : narrow≤wide/2) (p : ℝ × ℝ)
    (hp : globalOffTubeMask ε hδ p*exteriorResidualMask ε hw hn p ≠ 0) :
    δ/2 ≤ |tubeCoordinate ε p| ∧ narrow/2 ≤ |angularAxisX ε p| ∧
      narrow/2 ≤ |angularAxisY ε p| := by
  have he := (mul_ne_zero_iff.mp hp).2
  have ho := (mul_ne_zero_iff.mp hp).1
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    exact ho (tubeMask_off_zero ε hδ p h.le)
  · by_contra! h
    exact he (exterior_axisX_zero ε hw hn hwn p h.le)
  · by_contra! h
    exact he (exterior_axisY_zero ε hw hn hwn p h.le)

#print axioms centeredBump_nested
#print axioms exteriorResidualMask_bounds
#print axioms global_partition
#print axioms exterior_with_offTube_support
end Flandrin.OpposingGlobal
