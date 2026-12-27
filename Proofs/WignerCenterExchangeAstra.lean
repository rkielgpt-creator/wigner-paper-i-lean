module
public import WignerCenterLowPacketsAstra

@[expose] public section
/-! Moving the auxiliary frequency integrals through the actual weak
Cartesian pairing. Only L² data are needed in either spatial variable. -/
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Real OpposingCutoff OpposingCutoff.Small InverseCutoff OpposingGlobal
open Wigner.Opposing.Tube hiding alpha beta
open scoped RealInnerProductSpace ComplexConjugate

abbrev H4 := Lp ℂ 2 (volume : Measure Four)

def form (f g : H4) (K : Four → Four → ℂ) :=
  ∫ y : Four, (∫ x : Four, conj (g x) * K x y) * f y

theorem form_smul (f g : H4) (K : Four → Four → ℂ) (c : ℂ) :
    form f g (fun x y => c * K x y) = c * form f g K := by
  unfold form
  simp_rw [mul_left_comm (conj (g _)) c,integral_const_mul,mul_assoc c]
  rw [integral_const_mul]

def pref (b σ τ : ℝ) : ℂ := (4*(π:ℂ)*(b:ℂ)*frequency σ τ)^(-2:ℤ)

def core (b σ τ t : ℝ) (x y : Four) :=
  Complex.exp (exponent b (frequency σ τ) t (coord x) (coord y))

theorem form_physical {σ : ℝ} (hσ : 0 < σ) (ε τ t : ℝ) (f g : PhysicalH 4) :
    inner ℂ g (globalShearFamily 4 ε hσ (τ,t) f) =
      pref (shearB ε) σ τ *
      form (cartesianView 4 f) (cartesianView 4 g) (core (shearB ε) σ τ t) := by
  rw [globalShearFamily,dampedShear_exact,weyl_gaussian_columns,← form_smul]
  let vol := PiLp.volume_preserving_ofLp (Fin 4)
  let e := (MeasurableEquiv.toLp 2 (Xspace 4)).symm.measurableEmbedding
  rw [← vol.integral_comp e]
  apply integral_congr_ae
  filter_upwards [cartesianView_ae f] with y hy
  rw [hy,← vol.integral_comp e]
  congr 1
  apply integral_congr_ae
  filter_upwards [cartesianView_ae g] with x hx
  rw [hx]
  rfl

theorem packet_inner {r : ℝ} (hr : 0 < r) (a : ℝ) (w : Four) (f : H4) :
    (∫ x, conj (packet r a w x) * f x) = inner ℂ (vec r a w) f := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vec_ae hr a w] with x hx
  rw [hx,RCLike.inner_apply,mul_comm]

theorem inner_packet {r : ℝ} (hr : 0 < r) (a : ℝ) (w : Four) (f : H4) :
    (∫ x, conj (f x) * packet r a w x) = inner ℂ f (vec r a w) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vec_ae hr a w] with x hx
  rw [hx,RCLike.inner_apply,mul_comm]

variable {Z : Type*} [TopologicalSpace Z] [MeasureSpace Z] [OpensMeasurableSpace Z]
  [SFinite (volume : Measure Z)]

def packetPair (f g : H4) (r s a c : ℝ) (W : Z → ℂ) (u v : Z → Four)
    (p : Four × Four) (z : Z) : ℂ :=
  W z * ((conj (packet s c (v z) p.1) * f p.1) * (conj (g p.2) * packet r a (u z) p.2))

omit [SFinite (volume : Measure Z)] in
theorem packetPair_integrable {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (f g : H4)
    (a c : ℝ) {W : Z → ℂ} (hW : Integrable W) {u v : Z → Four}
    (hu : Continuous u) (hv : Continuous v) :
    Integrable (Function.uncurry (packetPair f g r s a c W u v))
      ((volume : Measure (Four × Four)).prod volume) := by
  have h₁ := ((packet_mem hs c (0 : Four)).norm).integrable_mul (Lp.memLp f).norm
  have h₂ := (Lp.memLp g).norm.integrable_mul (packet_mem hr a (0 : Four)).norm
  have h₃ : Integrable _ (volume : Measure (Four × Four)) := h₁.mul_prod h₂
  have h₄ := h₃.mul_prod hW.norm
  refine h₄.mono' ?_ ?_
  · have hsm := hW.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure (Four × Four))) (ν:=volume))
    have h₅ : Measurable (fun z : (Four × Four) × Z => conj (packet s c (v z.2) z.1.1) * f z.1.1 *
        (conj (g z.1.2) * packet r a (u z.2) z.1.2)) := by
      have hf := (Lp.stronglyMeasurable f).measurable
      have hg := (Lp.stronglyMeasurable g).measurable
      unfold packet gaussian
      fun_prop
    exact hsm.mul h₅.aestronglyMeasurable
  · refine ae_of_all _ fun z => le_of_eq ?_
    simp only [Function.uncurry,packetPair,Pi.mul_apply,norm_mul,Complex.norm_conj,
      packet_norm hr,packet_norm hs]
    ring

theorem packetPair_exchange {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (f g : H4)
    (a c : ℝ) {W : Z → ℂ} (hW : Integrable W) {u v : Z → Four}
    (hu : Continuous u) (hv : Continuous v) :
    form f g (fun x y => ∫ z, W z * (packet r a (u z) x * conj (packet s c (v z) y))) =
      ∫ z, W z * (inner ℂ (vec s c (v z)) f * inner ℂ g (vec r a (u z))) := by
  have h := packetPair_integrable hr hs f g a c hW hu hv
  refine Eq.trans ?_ ((integral_integral_swap h).trans ?_)
  · have hi : Integrable (fun p : Four × Four => ∫ z, packetPair f g r s a c W u v p z)
        (volume.prod volume) := h.integral_prod_left
    rw [Measure.volume_eq_prod (α:=Four) (β:=Four),integral_prod _ hi]
    unfold form
    apply integral_congr_ae
    filter_upwards with y
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    unfold packetPair
    ring
  · apply integral_congr_ae
    filter_upwards with z
    unfold packetPair
    rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul
      (fun y => conj (packet s c (v z) y)*f y) (fun x => conj (g x)*packet r a (u z) x),
      packet_inner hs,inner_packet hr]

end Flandrin.OpposingCenter.Pure
