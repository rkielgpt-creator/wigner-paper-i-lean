module
public import OpposingSmallGaussian
public import OpposingSmallBands

@[expose] public section

/-! Direct specialization to the original damped exponential on
the small-output region. All scalar Jacobians are in the weight E,
and all additional spatial cutoffs are in W. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Wigner.Opposing.Tube Metric
open scoped ComplexInnerProductSpace SchwartzMap ComplexConjugate

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

def DampedPairing (ν : Measure Ω) (β M q R : ℝ)
    (z t : Ω → ℝ) (E : Ω → ℂ) (W : Ω → Four → Four → ℂ)
    (B : Space Four →L[ℂ] Space Four) : Prop :=
  ∀ f g : Space Four, ⟪g,B f⟫ =
    ∫ u, E u * (∫ y in closedBall 0 R, f y *
      (∫ x, conj (g x) * (damped β M q (z u) (t u) y x * W u y x))) ∂ν

variable {ν : Measure Ω} {β M q R r s A C J : ℝ}
  {z t : Ω → ℝ} {E : Ω → ℂ} {W : Ω → Four → Four → ℂ}
  {H : Ω → Four → 𝓢(Four,ℂ)} {B : Space Four →L[ℂ] Space Four}
  {b : OrthonormalBasis ι ℝ Four} {k : ℕ}

def Attached (β M q R : ℝ) (z t : Ω → ℝ) (H : Ω → Four → 𝓢(Four,ℂ))
    (W : Ω → Four → Four → ℂ) : Prop :=
  ∀ u y, ‖y‖ ≤ R → ∀ x, H u y x =
    Complex.exp (residual β M q (z u) (t u) y x) * W u y x

theorem DampedPairing.represents (h : DampedPairing ν β M q R z t E W B)
    (hb : 0 < β) (hM : 0 < M) (hq : 0 < q) (hz : ∀ u, 0 < z u)
    (ht : ∀ u, 0 < t u) (hH : Attached β M q R z t H W) :
    Represents ν z (fun u => alpha β (q*z u) (t u)/q)
      (fun u => q*beta β (q*z u) (t u)) (fun u => gamma β (q*z u) (t u))
      E H (M*q) R B := by
  intro f g
  rw [h f g]
  apply integral_congr_ae
  filter_upwards with u
  apply congrArg (E u * ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  rw [mem_closedBall,dist_zero_right] at hy
  apply congrArg (f y * ·)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [column_damped hb hM hq (hz u) (ht u) y (hH u y hy)] with x hx
  rw [RCLike.inner_apply',hx]

theorem DampedPairing.band (h : DampedPairing ν β M q R z t E W B)
    (hb : 0 < β) (hM : 0 < M) (hq : 0 < q) (hz : ∀ u, 0 < z u)
    (ht : ∀ u, 0 < t u) (hH : Attached β M q R z t H W)
    (ha : ∀ u, |alpha β (q*z u) (t u)/q| ≤ A)
    (he : ∀ u, ‖E u‖ ≤ C * (1/2:ℝ)^k * (M*q)^2)
    (hx : ∀ u y, ‖y‖ ≤ R → ∀ x ∈ tsupport (H u y : Four → ℂ), ‖x‖ ≤ s)
    (hg : ∀ u, 2 * |alpha β (q*z u) (t u)/q| * s + |gamma β (q*z u) (t u)| * R < π*r)
    (hj : ∀ u y, ‖y‖ ≤ R → jet b 3 (H u y) ≤ J) :
    CartesianBand ν b (M*q) r R s A C J k B :=
  ⟨_,_,_,_,_,_,h.represents hb hM hq hz ht hH,ha,he,hx,hg,hj⟩

#print axioms DampedPairing.band
end Flandrin.OpposingCutoff.Small
