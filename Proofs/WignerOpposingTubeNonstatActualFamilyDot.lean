module
public import WignerOpposingTubeNonstatPhysicalUniformJetsDot
public import WignerOpposingTubeTemporalTimeDataDot
public import WignerOpposingTubeTemporalSmallFieldDot
@[expose] public section

/-! Actual physical nonstationary angular family for both retained
high and intermediate bands. Large Fourier index is normalized by
r=μ/n and small rest by ν=n/μ. All scale/annulus/energy constants
are fixed before the family index. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Set
open Flandrin.OpposingTemporal.Stationary
open Flandrin.OpposingTemporal.Stationary.Local
open scoped ContDiff Topology

structure TubeNonstatPhysicalIndex (high large:Bool)
    (ηmax gmin G νmax rmax:ℝ) where
  R:ℝ
  q:ℝ
  η:ℝ
  g:ℝ
  n:ℕ
  hR:1≤R
  hq:1≤q
  hRet:q^2≤R
  hRη:1≤R*η
  hη:0<η
  hηmax:η≤ηmax
  hgmin:gmin≤|g|
  hgmax:|g|≤G
  hq1:high=false→q=1
  hν:large=false→(n:ℝ)/(R*q^2*η)≤νmax
  hlarge:large=true→R*q^2*η≤(n:ℝ) ∧ (R*q^2*η)/(n:ℝ)≤rmax

def tubeNonstatMu {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):ℝ:=
  i.R*i.q^2*i.η

def tubeNonstatActualRatio {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):ℝ:=
  if large then tubeNonstatMu i/(i.n:ℝ) else (i.n:ℝ)/tubeNonstatMu i

def tubeNonstatActualOscScale {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):ℝ:=
  if large then (i.n:ℝ) else tubeNonstatMu i

theorem tubeNonstatMu_ge_square {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    i.q^2≤tubeNonstatMu i:=by
  unfold tubeNonstatMu
  calc
    _=1*i.q^2:=by ring
    _≤(i.R*i.η)*i.q^2:=mul_le_mul_of_nonneg_right i.hRη (sq_nonneg _)
    _=_:=by ring

theorem tubeNonstatActualOscScale_ge_mu {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    tubeNonstatMu i≤|tubeNonstatActualOscScale i|:=by
  have hμ:0<tubeNonstatMu i:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
  by_cases h:large=true
  · rw [tubeNonstatActualOscScale,ite_eq_left h,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (i.hlarge h).1
  · rw [tubeNonstatActualOscScale,ite_eq_right h,abs_of_nonneg hμ.le]

theorem tubeNonstatActualRatio_mem {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):
    tubeNonstatActualRatio i∈Icc (0:ℝ) (if large then rmax else νmax):=by
  have hμ:0<tubeNonstatMu i:=lt_of_lt_of_le (sq_pos_of_pos (zero_lt_one.trans_le i.hq)) (tubeNonstatMu_ge_square i)
  by_cases h:large=true
  · rw [tubeNonstatActualRatio,ite_eq_left h,ite_eq_left h]
    exact ⟨div_nonneg hμ.le (Nat.cast_nonneg _),(i.hlarge h).2⟩
  · have h':large=false:=Bool.eq_false_of_not_eq_true h
    rw [tubeNonstatActualRatio,ite_eq_right h,ite_eq_right h]
    exact ⟨div_nonneg (Nat.cast_nonneg _) hμ.le,i.hν h'⟩

theorem tubeNonstatActualSignedG_mem {high large:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    (hgmin:0<gmin):
    i.g∈tubeAngularSignedBand gmin G:=by
  unfold tubeAngularSignedBand
  by_cases hg:0≤ i.g
  · have h0:=i.hgmin
    have h1:=i.hgmax
    rw [abs_of_nonneg hg] at h0 h1
    exact Or.inr ⟨h0,h1⟩
  · have hneg:i.g≤0:=le_of_not_ge hg
    have h0:=i.hgmin
    have h1:=i.hgmax
    rw [abs_of_nonpos hneg] at h0 h1
    exact Or.inl ⟨by linarith,by linarith⟩

/-- The actual small remainder and large branch angular source. The
base is the same W=1 dressed amplitude; only the small remainder
receives the actual original partition mask. -/
def tubeNonstatActualAmplitude (high large:Bool) (e L Q ε:ℝ) (j:ℕ) (χ:ℝ→ℂ)
    (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax)
    (y:TubeNonstatFreeCoord×ℝ):ℂ :=
  let base:=tubeNonstatBase high e L Q j χ ζ FreqMid D E (1/i.R) i.q i.η i.g y
  if large then base else base*(tubeNonstatRestMask ε i.g (tubeNonstatActualRatio i) y:ℂ)

def tubeNonstatActualPhase (large:Bool) (ε:ℝ) {high:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):TubeNonstatFreeCoord×ℝ→ℝ:=
  tubeNonstatPhase large ε i.g (tubeNonstatActualRatio i)
def tubeNonstatActualSlope (large:Bool) (ε:ℝ) {high:Bool} {ηmax gmin G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):TubeNonstatFreeCoord×ℝ→ℝ:=
  tubeNonstatSlope large ε i.g (tubeNonstatActualRatio i)
def tubeNonstatActualReciprocal (large:Bool) (ε gmin:ℝ) {high:Bool} {ηmax G νmax rmax:ℝ}
    (i:TubeNonstatPhysicalIndex high large ηmax gmin G νmax rmax):TubeNonstatFreeCoord×ℝ→ℝ:=
  tubeNonstatReciprocal large (if large then 1/2 else 2*(gmin*ε)*tubeAngularPartitionInnerDot)
    ε i.g (tubeNonstatActualRatio i)

#print axioms tubeNonstatMu_ge_square
#print axioms tubeNonstatActualOscScale_ge_mu
#print axioms tubeNonstatActualRatio_mem
#print axioms tubeNonstatActualSignedG_mem
end Wigner.Opposing.Tube
