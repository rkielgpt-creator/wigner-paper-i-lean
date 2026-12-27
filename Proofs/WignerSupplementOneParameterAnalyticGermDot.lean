module
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ENat.Basic

@[expose] public section
noncomputable section

namespace Wigner.Supplement51.Parametric
open Filter Set
open scoped Topology

/-- Local analytic division in one real parameter, including the case that the
numerator is identically zero near the base point. No nonzero-value assumption
is made on the original denominator. -/
theorem oneParameter_analytic_division_dot {p : ℝ} {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (hfinite : analyticOrderAt f p ≠ ⊤)
    (hle : (analyticOrderNatAt f p : ℕ∞) ≤ analyticOrderAt g p) :
    ∃ c : ℝ → ℝ, AnalyticAt ℝ c p ∧
      g =ᶠ[𝓝 p] fun x => f x * c x := by
  obtain ⟨a,ha,ha0,hfa⟩ := hf.analyticOrderAt_ne_top.mp hfinite
  obtain ⟨b,hb,hgb⟩ := (natCast_le_analyticOrderAt hg).mp hle
  refine ⟨b / a,hb.div ha ha0,?_⟩
  have hane : ∀ᶠ x in 𝓝 p, a x ≠ 0 :=
    ha.continuousAt.preimage_mem_nhds (compl_singleton_mem_nhds_iff.2 ha0)
  filter_upwards [hfa,hgb,hane] with x hfx hgx hax
  change g x = f x * (b x / a x)
  simp only [hfx,hgx,smul_eq_mul]
  calc
    (x - p) ^ analyticOrderNatAt f p * b x =
        (x - p) ^ analyticOrderNatAt f p * (b x / a x * a x) := by
          rw [div_mul_cancel₀ _ hax]
    _ = ((x - p) ^ analyticOrderNatAt f p * a x) * (b x / a x) := by
      ac_rfl

/-- The actual subring of real analytic representatives in the ring of all
germs at a real point. This is not a ring of formal series. -/
def realAnalyticGermRingDot (p : ℝ) : Subring (Germ (𝓝 p) ℝ) where
  carrier := {x | ∃ f : ℝ → ℝ, AnalyticAt ℝ f p ∧ (f : Germ (𝓝 p) ℝ) = x}
  zero_mem' := ⟨0,analyticAt_const,rfl⟩
  one_mem' := ⟨1,analyticAt_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f + g,hf.add hg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f * g,hf.mul hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨-f,hf.neg,rfl⟩

abbrev RealAnalyticGermDot (p : ℝ) := ↥(realAnalyticGermRingDot p)

def realAnalyticGermOfDot (p : ℝ) (f : ℝ → ℝ) (hf : AnalyticAt ℝ f p) :
    RealAnalyticGermDot p :=
  ⟨(f : Germ (𝓝 p) ℝ),⟨f,hf,rfl⟩⟩

theorem realAnalyticGerm_rep_dot (p : ℝ) (x : RealAnalyticGermDot p) :
    ∃ f : ℝ → ℝ, ∃ hf : AnalyticAt ℝ f p, realAnalyticGermOfDot p f hf = x := by
  obtain ⟨f,hf,hx⟩ := x.property
  exact ⟨f,hf,Subtype.ext hx⟩

theorem realAnalyticGerm_nonzero_order_dot {p : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f p) (hne : realAnalyticGermOfDot p f hf ≠ 0) :
    analyticOrderAt f p ≠ ⊤ := by
  intro h
  apply hne
  apply Subtype.ext
  change (f : Germ (𝓝 p) ℝ) = ((0 : ℝ → ℝ) : Germ (𝓝 p) ℝ)
  exact Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp h)

theorem realAnalyticGerm_divides_dot {p : ℝ} {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (hne : realAnalyticGermOfDot p f hf ≠ 0)
    (hle : (analyticOrderNatAt f p : ℕ∞) ≤ analyticOrderAt g p) :
    realAnalyticGermOfDot p f hf ∣ realAnalyticGermOfDot p g hg := by
  obtain ⟨c,hc,heq⟩ := oneParameter_analytic_division_dot hf hg
    (realAnalyticGerm_nonzero_order_dot hf hne) hle
  refine ⟨realAnalyticGermOfDot p c hc,?_⟩
  apply Subtype.ext
  change (g : Germ (𝓝 p) ℝ) = (f : Germ (𝓝 p) ℝ) * (c : Germ (𝓝 p) ℝ)
  rw [← Germ.coe_mul]
  exact Germ.coe_eq.mpr heq

/-- Every ideal in the actual univariate analytic germ ring has a generator.
Selecting a nonzero germ of least analytic order permits rank drops at the
base point. In particular, division never uses a determinant whose value at
the point is assumed nonzero. -/
theorem realAnalyticGerm_principal_dot (p : ℝ) (I : Ideal (RealAnalyticGermDot p)) :
    ∃ a : RealAnalyticGermDot p, I = Ideal.span ({a} : Set (RealAnalyticGermDot p)) := by
  classical
  by_cases hI : I = ⊥
  · refine ⟨0,?_⟩
    rw [hI,Ideal.span_singleton_zero]
  have hex : ∃ y : RealAnalyticGermDot p, y ∈ I ∧ y ≠ 0 := by
    by_contra hn
    apply hI
    rw [Submodule.eq_bot_iff]
    intro y hy
    by_contra hy0
    exact hn ⟨y,hy,hy0⟩
  let P : ℕ → Prop := fun n =>
    ∃ (f : ℝ → ℝ) (hf : AnalyticAt ℝ f p),
      realAnalyticGermOfDot p f hf ∈ I ∧
      realAnalyticGermOfDot p f hf ≠ 0 ∧ analyticOrderNatAt f p = n
  have hP : ∃ n, P n := by
    obtain ⟨y,hy,hy0⟩ := hex
    obtain ⟨f,hf,rfl⟩ := realAnalyticGerm_rep_dot p y
    exact ⟨analyticOrderNatAt f p,f,hf,hy,hy0,rfl⟩
  obtain ⟨f,hf,hfI,hf0,hforder⟩ := Nat.find_spec hP
  let a := realAnalyticGermOfDot p f hf
  refine ⟨a,le_antisymm ?_ ?_⟩
  · intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]
      exact (Ideal.span ({a} : Set (RealAnalyticGermDot p))).zero_mem
    obtain ⟨g,hg,rfl⟩ := realAnalyticGerm_rep_dot p y
    have hmin : Nat.find hP ≤ analyticOrderNatAt g p :=
      Nat.find_min' hP ⟨g,hg,hy,hy0,rfl⟩
    have hgo := realAnalyticGerm_nonzero_order_dot hg hy0
    have hle : (analyticOrderNatAt f p : ℕ∞) ≤ analyticOrderAt g p := by
      rw [hforder,← Nat.cast_analyticOrderNatAt hgo]
      exact ENat.natCast_le_natCast.mpr hmin
    exact Ideal.mem_span_singleton.mpr (realAnalyticGerm_divides_dot hf hg hf0 hle)
  · apply Ideal.span_le.mpr
    intro y hy
    have heq := Set.mem_singleton_iff.mp hy
    rw [heq]
    exact hfI

theorem realAnalyticGerm_noetherian_dot (p : ℝ) :
    IsNoetherianRing (RealAnalyticGermDot p) := by
  classical
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  obtain ⟨a,ha⟩ := realAnalyticGerm_principal_dot p I
  refine ⟨{a},?_⟩
  simpa only [Finset.coe_singleton] using ha.symm

#check oneParameter_analytic_division_dot
#print axioms oneParameter_analytic_division_dot
#check realAnalyticGermRingDot
#print axioms realAnalyticGermRingDot
#check RealAnalyticGermDot
#print axioms RealAnalyticGermDot
#check realAnalyticGermOfDot
#print axioms realAnalyticGermOfDot
#check realAnalyticGerm_rep_dot
#print axioms realAnalyticGerm_rep_dot
#check realAnalyticGerm_nonzero_order_dot
#print axioms realAnalyticGerm_nonzero_order_dot
#check realAnalyticGerm_divides_dot
#print axioms realAnalyticGerm_divides_dot
#check realAnalyticGerm_principal_dot
#print axioms realAnalyticGerm_principal_dot
#check realAnalyticGerm_noetherian_dot
#print axioms realAnalyticGerm_noetherian_dot

end Wigner.Supplement51.Parametric
