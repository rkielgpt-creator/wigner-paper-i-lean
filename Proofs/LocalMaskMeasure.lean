module
public import LocalBandAssembly
public import LocalOrbitTransfer

@[expose] public section

/-! A finite mask of product bumps as a single scalar translation
kernel on the comparison chart. The first coordinate carries counting
measure. The other two are the normalized integration variables. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set

abbrev MaskIndex := ℕ × ℕ
abbrev MaskPoint (s : Finset MaskIndex) := ↥s × (ℝ × ℝ)

def maskMeasure (s : Finset MaskIndex) : Measure (MaskPoint s) :=
  Measure.count.prod (volume.prod volume)

def maskArgs (r : ℝ) (p : MaskIndex) (z : ℝ × ℝ) : ℝ × ℝ :=
  (scale r p.1*z.1,scale (scale r p.1) p.2*z.2)

def maskWeight (ψ χ : MaskIndex → ℝ → ℂ) (a b r : ℝ) (p : MaskIndex)
    (z : ℝ × ℝ) : ℂ :=
  (χ p z.2 * shiftCharacterDot (b*scale (scale r p.1) p.2) z.2) *
    (ψ p z.1 * shiftCharacterDot (a*scale r p.1) z.1)

def maskKernel (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (a b r : ℝ) (z : MaskPoint s) := maskWeight ψ χ a b r z.1 z.2

def maskMap {G : Type*} (s : Finset MaskIndex) (g : ℝ × ℝ → G)
    (r : ℝ) (z : MaskPoint s) := g (maskArgs r z.1 z.2)

variable {P r : ℝ} {ψ χ : MaskIndex → ℝ → ℂ} {s : Finset MaskIndex} {G : Type*}

theorem maskWeight_support {p : MaskIndex} (hψ : LocalBump (ψ p) P)
    (hχ : LocalBump (χ p) P) (a b r : ℝ) {z : ℝ × ℝ}
    (h : maskWeight ψ χ a b r p z ≠ 0) : z ∈ Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2 := by
  constructor
  · by_contra hn
    exact h (by simp [maskWeight,hψ.support _ hn])
  · by_contra hn
    exact h (by simp [maskWeight,hχ.support _ hn])

theorem maskWeight_cont {p : MaskIndex} (hψ : LocalBump (ψ p) P)
    (hχ : LocalBump (χ p) P) (a b r : ℝ) :
    Continuous (maskWeight ψ χ a b r p) := by
  have hf := hψ.cont
  have hg := hχ.cont
  unfold maskWeight shiftCharacterDot
  fun_prop

theorem maskWeight_integrable {p : MaskIndex} (hψ : LocalBump (ψ p) P)
    (hχ : LocalBump (χ p) P) (a b r : ℝ) :
    Integrable (maskWeight ψ χ a b r p) (volume.prod volume) := by
  apply (maskWeight_cont hψ hχ a b r).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
  exact fun _ h => maskWeight_support hψ hχ a b r h

theorem maskKernel_integrable (hψ : ∀ p ∈ s, LocalBump (ψ p) P)
    (hχ : ∀ p ∈ s, LocalBump (χ p) P) (a b r : ℝ) :
    Integrable (maskKernel s ψ χ a b r) (maskMeasure s) := by
  have hm : Measurable (maskKernel s ψ χ a b r) :=
    measurable_from_prod_countable_right fun p =>
      (maskWeight_cont (hψ p p.2) (hχ p p.2) a b r).measurable
  exact (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun p => maskWeight_integrable (hψ p p.2) (hχ p p.2) a b r,Integrable.of_finite⟩

theorem maskMap_measurable [MeasurableSpace G] (s : Finset MaskIndex)
    {g : ℝ × ℝ → G} (hg : Measurable g) (r : ℝ) : Measurable (maskMap s g r) := by
  apply measurable_from_prod_countable_right
  intro p
  exact hg.comp (show Measurable (maskArgs r p) by unfold maskArgs; fun_prop)

theorem maskArgs_small (hr : 0 < r) (p : MaskIndex) {z : ℝ × ℝ}
    (hz : z ∈ Icc (-2:ℝ) 2 ×ˢ Icc (-2:ℝ) 2) :
    |(maskArgs r p z).1| ≤ 2*r ∧ |(maskArgs r p z).2| ≤ 2*r := by
  have hd := scale_pos hr p.1
  have he := scale_pos hd p.2
  dsimp only [maskArgs]
  rw [abs_mul,abs_mul,abs_of_pos hd,abs_of_pos he]
  exact ⟨(mul_le_mul (scale_le hr.le p.1) (abs_le.mpr hz.1)
    (abs_nonneg _) hr.le).trans_eq (mul_comm _ _),
    (mul_le_mul ((scale_le hd.le p.2).trans (scale_le hr.le p.1)) (abs_le.mpr hz.2)
      (abs_nonneg _) hr.le).trans_eq (mul_comm _ _)⟩

#print axioms maskKernel_integrable
#print axioms maskMap_measurable
#print axioms maskArgs_small
end Flandrin.Graph
