module
public import SupplementGraphStripDecay

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator ContDiff

def stripKernel (P Q : Mat d) (u : ℝ × ℝ) (κ : ℝ → ℂ) (y : ℝ) :=
  κ y * (stripAmplitude P Q u y : ℂ)

def stripOrbit (P Q : Mat d) (u : ℝ × ℝ) (v : PhysicalH d) (y : ℝ) :=
  chartLift (stripCurve P Q u y) v

variable {P Q : Mat d} {u : ℝ × ℝ} {r x y : ℝ} {κ : ℝ → ℂ}

theorem strip_integrable (hκ : Integrable κ)
    (hs : Function.support κ ⊆ Icc (-r) r) (v : PhysicalH d)
    (ha : ∀ y : ℝ, |y| ≤ r → ContDiffAt ℝ ∞ (Function.uncurry (stripAmplitude P Q)) (u,y))
    (hc : ContinuousOn (stripOrbit P Q u v) (Icc (-r) r)) :
    Integrable (fun y => stripKernel P Q u κ y • stripOrbit P Q u v y) := by
  have hm : ContinuousOn (fun y => (stripAmplitude P Q u y : ℂ)) (Icc (-r) r) := by
    intro y hy
    have ht := (ha y (abs_le.mpr hy)).continuousAt.comp
      (f := fun t : ℝ => (u,t)) (x := y) (continuous_const.prodMk continuous_id).continuousAt
    exact (Complex.continuous_ofReal.continuousAt.comp ht).continuousWithinAt
  have hk : IntegrableOn (stripKernel P Q u κ) (Icc (-r) r) :=
    (hκ.integrableOn).smul_continuousOn hm isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    (hk.smul_continuousOn hc isCompact_Icc)
  intro y hy
  apply hs
  intro hz
  exact hy (by simp [stripKernel,hz])

theorem strip_total (hp : P.PosDef) (hq : Q.IsSymm)
    (hu : u.1 ≠ 0) (hx : u.2/u.1 = x) (v : PhysicalH d)
    (he : physical (mix P Q x y) =
      (chartLift (stripCurve P Q u y)).trans (physical (x • P))) :
    totalOp (mix P Q x y) v =
      (factor (x • P) : ℂ)⁻¹ • physical (x • P)
        ((stripAmplitude P Q u y:ℂ) • stripOrbit P Q u v y) := by
  obtain ⟨_,_,hf⟩ := factor_decay hp
  have hn := Complex.ofReal_ne_zero.mpr (hf x).1.ne'
  have hs : P.IsSymm := by simpa [Matrix.IsSymm] using hp.isHermitian.eq
  rw [stripAmplitude_formula hs hq hu,hx,Complex.ofReal_div,map_smul,smul_smul,
    div_eq_mul_inv,inv_mul_cancel_left₀ hn]
  change (factor (mix P Q x y):ℂ)⁻¹ • physical (mix P Q x y) v = _
  rw [he]
  rfl

theorem strip_integral (hp : P.PosDef) (hq : Q.IsSymm)
    (hu : u.1 ≠ 0) (hx : u.2/u.1 = x) (v : PhysicalH d)
    (he : ∀ y ∈ Function.support κ, physical (mix P Q x y) =
      (chartLift (stripCurve P Q u y)).trans (physical (x • P))) :
    (∫ y, κ y • totalOp (mix P Q x y) v) =
      (factor (x • P):ℂ)⁻¹ • (physical (x • P))
        (∫ y, stripKernel P Q u κ y • stripOrbit P Q u v y) := by
  change _ = (factor (x • P):ℂ)⁻¹ • (physical (x • P)).toLinearIsometry
    (∫ y, stripKernel P Q u κ y • stripOrbit P Q u v y)
  rw [← (physical (x • P)).toLinearIsometry.integral_comp_comm, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : κ y = 0
  · simp [hy,stripKernel]
  rw [strip_total hp hq hu hx v (he y hy),smul_comm (κ y),stripKernel,mul_smul]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry,map_smul]

#print axioms strip_integral
end Flandrin.Graph
