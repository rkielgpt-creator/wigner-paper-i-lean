module
public import ShearVacuumFourier
@[expose] public section
noncomputable section
namespace Flandrin.ShearVacuum
open Complex MeasureTheory Shear ShearSchur
open scoped Real ComplexConjugate ComplexInnerProductSpace
variable {b : ℝ} {s : ℂ} {d : ℕ}

def slice (b : ℝ) (s : ℂ) (t : ℝ) (q p : Xspace d) : ℂ :=
  symbol b s t (fun i => (q i,p i))

def entry (b : ℝ) (s : ℂ) (t : ℝ) (f g : PhysicalH d) (x y : Xspace d) :=
  conj (g x) * tensor d (kernel b s t) x y * f y

theorem slice_integral (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) (f g : PhysicalH d)
    (q : Xspace d) (hq : Integrable (slice b s t q) volume) :
    (∫ p, slice b s t q p * wignerN f g q p) =
    (2:ℂ)^d * ∫ y, entry b s t f g (reflectAt q y) y := by
  let M (y : Xspace d) := f y * conj (g (reflectAt q y))
  have hM : Integrable M volume :=
    (Lp.memLp f).integrable_mul ((Lp.memLp g).comp_measurePreserving (reflect_preserving q)).star
  let G (p y : Xspace d) := slice b s t q p * packetPhase q p y * M y
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hu : Continuous (fun z : Xspace d × Xspace d => packetPhase q z.1 z.2) := by
      unfold packetPhase
      fun_prop
    have hv : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
      have hv := (hq.mul_prod hM).aestronglyMeasurable.mul hu.aestronglyMeasurable
      apply hv.congr
      filter_upwards with z
      exact mul_right_comm (slice b s t q z.1) (M z.2) (packetPhase q z.1 z.2)
    apply (hq.norm.mul_prod hM.norm).mono' hv
    exact ae_of_all _ fun ⟨p,y⟩ => by simp [Function.uncurry,G,packetPhase_unit]
  have hp (p : Xspace d) :
      slice b s t q p * wignerN f g q p = (π:ℂ)⁻¹^d * ∫ y, G p y := by
    rw [wigner_reflected_integral,mul_left_comm,←integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    unfold G M
    ring
  have hy (y : Xspace d) :
      (∫ p, G p y) = (2*(π:ℂ))^d * entry b s t f g (reflectAt q y) y := by
    unfold G M slice entry
    rw [integral_mul_const,freq_tensor hb hs]
    ring
  simp_rw [hp]
  rw [integral_const_mul,integral_integral_swap hi]
  simp_rw [hy]
  rw [integral_const_mul,←mul_assoc,←mul_pow, mul_left_comm, inv_mul_cancel₀
    (ofReal_ne_zero.mpr Real.pi_ne_zero),mul_one]

theorem position_integral (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) (f g : PhysicalH d) :
    ⟪g,weyl d hb hs t f⟫ = (2:ℂ)^d * ∫ q, ∫ y, entry b s t f g (reflectAt q y) y := by
  have hw := (join_volume d).symm (joinPhase d)
  have hA := hw.integrable_comp_of_integrable (symbol_L1 hb hs t)
  have hB := hw.integrable_comp_of_integrable (weighted_L1 (symbol_L1 hb hs t) f g)
  rw [Measure.volume_eq_prod] at hA hB
  rw [pairing,← hw.integral_comp',Measure.volume_eq_prod,← integral_const_mul]
  refine (integral_prod _ hB).trans ?_
  apply integral_congr_ae
  filter_upwards [hA.prod_right_ae] with q hq
  exact slice_integral hb hs t f g q hq

#print axioms position_integral
end Flandrin.ShearVacuum
