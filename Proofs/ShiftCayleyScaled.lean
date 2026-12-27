module
public import ShiftCayleyBounds
public import LocalBandComparison
public import SupplementGraphDouble

@[expose] public section

/-! The unscaled infinitesimal equation for the shifted physical
family implies the exact rescaled generator required by the
van der Corput estimate. -/
noncomputable section
namespace Flandrin.Graph
open Matrix Filter Wigner.SupplementPV ShiftArgs Set Metric
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {P Q : Mat d} {hd : 0 < d} {U : LocalFamily d}

def shiftedFamily (U : LocalFamily d) (p : ShiftArgs) (v : PhysicalH d) :=
  twiceShift (fun t => U t p.2.1) p.2.2.1 p.2.2.2 v

def generatorAt (hd : 0 < d) (U : LocalFamily d) (P Q : Mat d) (p : ShiftArgs) :=
  ∀ w : FockH d, ∃ z, embed hd z = shiftedFamily U p (embed hd w) p.1 ∧
    HasDerivAt (shiftedFamily U p (embed hd w))
      (Complex.I • symbol hd (coeffFamily P Q p) z) p.1

def GeneratorLaw (hd : 0 < d) (U : LocalFamily d) (P Q : Mat d) : Prop :=
  ∀ᶠ p in 𝓝 0, generatorAt hd U P Q p

theorem shiftedFamily_scale (U : LocalFamily d) (δ x y h k : ℝ) (v : PhysicalH d) :
    twiceShift (fun t => U (δ*t) y) h k v =
      shiftedFamily U (x,y,δ*h,δ*k) v ∘ (fun t => δ*t) := by
  funext t
  simp only [twiceShift,shiftedFamily,relativeUnitaryDot,Function.comp_apply,mul_add]

theorem scaled_generator {δ y h k t : ℝ} {B : Mat d}
    (he : generatorAt hd U P Q (δ*t,y,δ*h,δ*k))
    (hf : coeffFamily P Q (δ*t,y,δ*h,δ*k) = (δ*h*(δ*k)) • B) (w : FockH d) :
    ∃ z, embed hd z = twiceShift (fun s => U (δ*s) y) h k (embed hd w) t ∧
      HasDerivAt (twiceShift (fun s => U (δ*s) y) h k (embed hd w))
        ((Complex.I * ((δ^3*h*k:ℝ):ℂ)) • symbol hd B z) t := by
  obtain ⟨z,hz,hh⟩ := he w
  rw [shiftedFamily_scale U δ (δ*t)]
  refine ⟨z,hz,?_⟩
  have ht : HasDerivAt (fun s => δ*s) δ t := by
    simpa using (hasDerivAt_id' t).const_mul δ
  have h₁ := hh.scomp t ht
  rw [hf,map_smul] at h₁
  change HasDerivAt _ (δ • Complex.I • ((δ*h*(δ*k)) • symbol hd B z)) t at h₁
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ),RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_smul,smul_smul] at h₁
  have heq : Complex.I * ((δ^3*h*k:ℝ):ℂ) =
      (δ:ℂ) * (Complex.I * ((δ*h*(δ*k):ℝ):ℂ)) := by push_cast;ring
  rw [heq,←mul_assoc]
  exact h₁

def BodyLaw (hd : 0 < d) (U : LocalFamily d) (P Q : Mat d) : Prop :=
  ∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
    BodyAt hd (fun t => U t p.2) (coeffC P Q p.1 p.2) (coeffG P Q p.1 p.2) p.1

theorem BodyLaw.generator (h : BodyLaw hd U P Q) : GeneratorLaw hd U P Q := by
  have h₀ {f : ShiftArgs → ℝ} (hf : Continuous f) (hz : f 0 = 0) :
      ∀ᶠ p in 𝓝 (0 : ShiftArgs),
        BodyAt hd (fun t => U t p.2.1) (coeffC P Q (f p) p.2.1)
          (coeffG P Q (f p) p.2.1) (f p) := by
    have ht : Tendsto (fun p => (f p,p.2.1)) (𝓝 0) (𝓝 0) := by
      simpa [hz] using! (hf.prodMk continuous_snd.fst).tendsto 0
    exact ht.eventually h
  filter_upwards [h₀ (f := fun p => p.1) (by fun_prop) rfl,
    h₀ (f := fun p => p.1+p.2.2.1) (by fun_prop) (by simp),
    h₀ (f := fun p => p.1+p.2.2.2) (by fun_prop) (by simp),
    h₀ (f := fun p => p.1+p.2.2.2+p.2.2.1) (by fun_prop) (by simp)] with p hx hh hk hj
  exact mixed_derivative hx hh hk hj

#print axioms BodyLaw.generator
#print axioms scaled_generator
end Flandrin.Graph
