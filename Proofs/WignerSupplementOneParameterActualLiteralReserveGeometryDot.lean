module
public import WignerSupplementOneParameterActualCompactGramChoiceDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Metric Matrix Wigner.SupplementPV
open scoped Topology Matrix BigOperators ContDiff

/-- The remaining three actual chronological letters of the first
positive block after reserving its first fine-scale letter. -/
def oneParamIntrinsicReserveSuffixSignsDot (flip : Bool) : Fin 3→Bool :=
  fun i=>oneParamIntrinsicReserveBlockSignDot flip i.succ

def oneParamIntrinsicReserveSuffixTimesDot (τ ρ : ℝ) (z : Fin 3→ℝ) : Fin 3→ℝ :=
  fun i=>oneParamIntrinsicReserveBlockRateDot τ ρ i.succ*z i

theorem oneParamIntrinsicReserveSuffixTimes_norm_dot {τ ρ : ℝ}
    (hτ : 0<τ) (hρ : ρ∈Icc (0:ℝ) 1) (z : Fin 3→ℝ) (hz : ‖z‖≤3) :
    ‖oneParamIntrinsicReserveSuffixTimesDot τ ρ z‖≤3*τ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤3*τ)).mpr
  intro i
  have hRate : 0≤oneParamIntrinsicReserveBlockRateDot τ ρ i.succ ∧
      oneParamIntrinsicReserveBlockRateDot τ ρ i.succ≤τ := by
    unfold oneParamIntrinsicReserveBlockRateDot
    split
    · exact ⟨hτ.le,le_rfl⟩
    · exact ⟨mul_nonneg hτ.le hρ.1,mul_le_of_le_one_right hτ.le hρ.2⟩
  unfold oneParamIntrinsicReserveSuffixTimesDot
  rw [norm_mul,Real.norm_eq_abs (oneParamIntrinsicReserveBlockRateDot τ ρ i.succ),
    abs_of_nonneg hRate.1]
  exact (mul_le_mul hRate.2 ((norm_le_pi_norm z i).trans hz) (norm_nonneg _) hτ.le).trans
    (by rw [mul_comm τ 3])

/-- The actual remaining positive blocks after a single fine
reserve letter and its three-letter suffix. -/
def oneParamActualLiteralInnerWordDot {G : Type*} [Group G]
    (h : ℝ→G) (n : ℕ) (τ ρ : ℝ) (flip : Bool) (x : Fin (n*4)→ℝ) : G :=
  oneParamCanonicalPhysicalWordDot h (oneParamIntrinsicReserveSignsDot n flip)
    (oneParamIntrinsicReserveRatesDot n τ ρ) x

/-- The relative actual translation moving the first fine letter
from its zero argument to its physical argument τt. The same
actual three signed letters are kept fixed in the reserve suffix. -/
def oneParamActualLiteralReserveMotionDot {G : Type*} [Group G]
    (h : ℝ→G) (τ ρ : ℝ) (flip : Bool) (z : Fin 3→ℝ) (t s : ℝ) : G :=
  let bB := oneParamIntrinsicReserveSuffixSignsDot flip
  let yB := oneParamIntrinsicReserveSuffixTimesDot τ ρ z
  let B := oneParamSignedLineWordDot h
    (oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB)
  oneParamActualReserveMotionDot (fun y=>oneParamSignedLineFactorDot h (!flip,ρ*y)) B (τ*t) s

section Geometry
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Literal local endpoint realization, with the same intrinsic
moving insertion tangent for the moving direction and every
actual physical signed inner-word column. No inverse of this
tangent map, ambient full-rank premise, or faithful representation
is required. The true inverse chart decodes its actual endpoints
on a compact set. -/
structure OneParamActualLiteralReserveRealizationDot
    (C : PaperLocalAnalyticGroupChartDot G E) {d M : ℕ}
    (motion : ℝ→G) (W : (Fin M→ℝ)→G)
    (Wmat : (Fin M→ℝ)→Matrix (Fin d) (Fin M) ℝ) (speed : ℝ) where
  Q : ℝ→(Fin M→ℝ)→E
  V : ℝ→(Fin M→ℝ)→((Fin d→ℝ)→L[ℝ] E)
  vel : ℝ→Fin d→ℝ
  smooth : ContDiff ℝ 1 (Function.uncurry Q)
  motion_zero : motion 0=1
  velocity_bound : ∀ s∈Icc (0:ℝ) 1,‖vel s‖≤speed
  actual_chart : ∀ z∈oneParamActualMovingCompactDomainDot M,
    Q z.1 z.2=C.chart (motion z.1*W z.2)
  compact_image : IsCompact ((Function.uncurry Q) '' oneParamActualMovingCompactDomainDot M)
  continuous_decode : ContinuousOn C.chart.symm
    ((Function.uncurry Q) '' oneParamActualMovingCompactDomainDot M)
  actual_decode : ∀ z∈oneParamActualMovingCompactDomainDot M,
    C.chart.symm (Q z.1 z.2)=motion z.1*W z.2
  motion_derivative : ∀ s∈Icc (0:ℝ) 1,∀ x∈closedBall (0:Fin M→ℝ) 3,
    HasDerivAt (fun y : ℝ=>Q y x) (V s x (vel s)) s
  physical_columns : ∀ s∈Icc (0:ℝ) 1,∀ x∈closedBall (0:Fin M→ℝ) 3,
    ∀ i : Fin M,fderiv ℝ (Q s) x (Pi.single i (1:ℝ))=
      V s x (Wmat x *ᵥ Pi.single i (1:ℝ))

variable (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
  (g : ℝ→ℝ→G) {p : ℝ}
  (A : OneParamWordBodyChartDot (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
    (oneParamActualChartCoordinateBracketDot C e))
  (δ u : ℝ) (F : oneParamWordPointFrameDot A δ u) (J : ℕ→ℝ) (T r : ℝ)

/-- True literal reserve geometry at the same physical Gram
clock τ. Its three outside coordinates and fine reserve variable
range over the actual radius-three test cube. The previously
proved general moving collar is used at 3τ, but every inner
physical letter still has its true rate τ or τρ. The true
normalized relative motion has speed at most 48 τ J₀ ρ. -/
theorem oneParamHeldFrame_actual_literalReserve_geometry_dot
    (D : OneParamActualLineHeldFrameDataDot C e g A δ u F J T r)
    {n : ℕ} {K : Set ℝ} (hu : u∈K) {R₀ : ℝ}
    (hCollar : ∀ q∈K,∀ y : OneParamReservePhysicalLeafTimesDot 3 (n*4),‖y‖≤R₀→
      ∀ (b : Bool) (bB : Fin 3→Bool) (bW : Fin (n*4)→Bool),
      OneParamActualEndpointPairAtDot C (oneParamReserveMotionWordExprDot g b bB)
        (oneParamReserveInnerWordExprDot g bW) (q,y))
    (τ ρ : ℝ) (hτ : 0<τ) (hτ1 : 3*τ≤1)
    (hτr : 4*(3*τ)<r) (hτR : 4*(3*τ)≤R₀)
    (hJ : ∀ k,0≤J k) (hρ : ρ∈Icc (0:ℝ) 1)
    (flip : Bool) (z : Fin 3→ℝ) (hz : ‖z‖≤3)
    (t : ℝ) (ht : |t|≤3) :
    let h := fun q : ℝ=>g u (δ*q)
    let W := oneParamActualLiteralInnerWordDot h n τ ρ flip
    let M := oneParamActualLiteralReserveMotionDot h τ ρ flip z t
    let v := oneParamNormalizedBodyInFrameDot A δ u F
    let Wmat := oneParamCanonicalNormalizedRightMatrixDot D.R
      (fun q=>Ring.inverse (D.R q)) v (oneParamIntrinsicReserveSignsDot n flip)
      (oneParamIntrinsicReserveRatesDot n τ ρ)
    Nonempty (OneParamActualLiteralReserveRealizationDot C M W Wmat (48*τ*J 0*ρ)) := by
  let h := fun q : ℝ=>g u (δ*q)
  let bB := oneParamIntrinsicReserveSuffixSignsDot flip
  let yB := oneParamIntrinsicReserveSuffixTimesDot τ ρ z
  let bW := oneParamIntrinsicReserveSignsDot n flip
  let rates := oneParamIntrinsicReserveRatesDot n τ ρ
  let suf := oneParamCoordinateWordTimesDot (oneParamCanonicalWordIndicesDot bB) yB
  let M := oneParamActualLiteralReserveMotionDot h τ ρ flip z t
  let W := oneParamActualLiteralInnerWordDot h n τ ρ flip
  let v := oneParamNormalizedBodyInFrameDot A δ u F
  let U := fun q=>Ring.inverse (D.R q)
  let S := oneParamNormalizedFrameReconstructDot A δ u F
  let vel := oneParamNormalizedReserveVelocityDot D.R U v suf (!flip) ρ (τ*t)
  let V := fun s x=>oneParamActualMovingChartVDot C e S (M s) (W x)
  have hyB : ‖yB‖≤3*τ := oneParamIntrinsicReserveSuffixTimes_norm_dot hτ hρ z hz
  have hTime : |τ*t|≤3*τ := by
    rw [abs_mul,abs_of_nonneg hτ.le]
    exact (mul_le_mul_of_nonneg_left ht hτ.le).trans (by rw [mul_comm τ 3])
  have hClock : |ρ*(τ*t)|≤3*τ := by
    rw [abs_mul,abs_of_nonneg hρ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hρ.2).trans hTime
  have hd (i : Fin (n*4)) : rates i∈Icc (0:ℝ) (3*τ) := by
    have hi := oneParamIntrinsicReserveRates_nonneg_le_dot n hτ hρ i
    exact ⟨hi.1,hi.2.trans (by linarith)⟩
  have hGeo := oneParamHeldFrame_actual_moving_geometry_dot C e g A δ u F J T r D
    hu hCollar (3*τ) ρ (τ*t) (by positivity) hτ1 hτr hτR hρ.1 hClock
    yB hyB rates hd (!flip) bB bW
  obtain ⟨Q,hQ,hM₀,hVel,hValue,hCompact,hDec,hDecode,hDiff⟩ := hGeo.2.2.2
  have hSpeed (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖vel s‖≤48*τ*J 0*ρ := by
    calc
      ‖vel s‖≤(2:ℝ)^3*(ρ*|τ*t| *(2*J 0)) := hVel s hs
      _≤(2:ℝ)^3*(ρ*(3*τ)*(2*J 0)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTime hρ.1)
            (mul_nonneg (by norm_num) (hJ 0))) (by positivity)
      _=48*τ*J 0*ρ := by ring
  exact ⟨{
    Q := Q, V := V, vel := vel, smooth := hQ, motion_zero := hM₀,
    velocity_bound := hSpeed, actual_chart := hValue, compact_image := hCompact,
    continuous_decode := hDec, actual_decode := hDecode,
    motion_derivative := fun s hs x hx=>(hDiff s hs x hx).1,
    physical_columns := fun s hs x hx=>(hDiff s hs x hx).2.2 }⟩

/-- Replace a physical matrix by its exact coefficient matrix on
the whole relevant cube. The actual group motion, word, chart,
velocity, and decoder remain unchanged. -/
def OneParamActualLiteralReserveRealizationDot.replaceMatrix
    {d M : ℕ} {motion : ℝ→G} {W : (Fin M→ℝ)→G}
    {Wmat Wcoeff : (Fin M→ℝ)→Matrix (Fin d) (Fin M) ℝ} {speed : ℝ}
    (H : OneParamActualLiteralReserveRealizationDot C motion W Wmat speed)
    (hEq : ∀ x∈closedBall (0:Fin M→ℝ) 3,Wcoeff x=Wmat x) :
    OneParamActualLiteralReserveRealizationDot C motion W Wcoeff speed :=
  { Q := H.Q, V := H.V, vel := H.vel, smooth := H.smooth, motion_zero := H.motion_zero,
    velocity_bound := H.velocity_bound, actual_chart := H.actual_chart,
    compact_image := H.compact_image, continuous_decode := H.continuous_decode,
    actual_decode := H.actual_decode, motion_derivative := H.motion_derivative,
    physical_columns := fun s hs x hx i=>by
      rw [hEq x hx]
      exact H.physical_columns s hs x hx i }

end Geometry

#check oneParamIntrinsicReserveSuffixSignsDot
#print axioms oneParamIntrinsicReserveSuffixSignsDot
#check oneParamIntrinsicReserveSuffixTimesDot
#print axioms oneParamIntrinsicReserveSuffixTimesDot
#check oneParamIntrinsicReserveSuffixTimes_norm_dot
#print axioms oneParamIntrinsicReserveSuffixTimes_norm_dot
#check oneParamActualLiteralInnerWordDot
#print axioms oneParamActualLiteralInnerWordDot
#check oneParamActualLiteralReserveMotionDot
#print axioms oneParamActualLiteralReserveMotionDot
#check OneParamActualLiteralReserveRealizationDot
#print axioms OneParamActualLiteralReserveRealizationDot
#check oneParamHeldFrame_actual_literalReserve_geometry_dot
#print axioms oneParamHeldFrame_actual_literalReserve_geometry_dot
#check OneParamActualLiteralReserveRealizationDot.replaceMatrix
#print axioms OneParamActualLiteralReserveRealizationDot.replaceMatrix

end Wigner.Supplement51.Parametric
