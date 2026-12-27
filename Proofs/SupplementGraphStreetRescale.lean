module
public import SupplementGraphStreetProfiles

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ContDiff

variable {d : ℕ}

structure StreetBump (a : ℝ) (M : ℕ → ℝ) (ψ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  support : ∀ t : ℝ, a/2 ≤ |t| → ψ t = 0
  cancel : (∫ t, ψ t) = 0
  jets : ∀ n : ℕ, ∀ t : ℝ, ‖iteratedDeriv n ψ t‖ ≤ M n

def shrinkBump (σ : ℝ) (ψ : ℝ → ℂ) (x : ℝ) := (σ⁻¹:ℝ) • ψ (σ⁻¹ * x)

def shrinkJet (a : ℝ) (M : ℕ → ℝ) (n : ℕ) := ((a/8)⁻¹)^(n+1) * |M n|

variable {a σ r : ℝ} {M : ℕ → ℝ} {ψ : ℝ → ℂ}

theorem StreetProfile.shrink (h : StreetProfile M ψ) (ha : 0 < a)
    (hl : a/8 ≤ σ) (hr : σ ≤ a/4) : StreetBump a (shrinkJet a M) (shrinkBump σ ψ) := by
  have hs : 0 < σ := by linarith
  have hu : ContDiff ℝ ∞ (fun x => ψ (σ⁻¹*x)) := h.smooth.comp (by fun_prop)
  refine ⟨(contDiff_const (c := σ⁻¹)).smul hu,?_,?_,?_⟩
  · intro t ht
    have he : 2 ≤ |σ⁻¹*t| := by
      rw [abs_mul,abs_inv,abs_of_pos hs,le_inv_mul_iff₀ hs]
      linarith
    rw [shrinkBump,h.annulus _ (Or.inr he),smul_zero]
  · change (∫ t : ℝ, σ⁻¹ • ψ (σ⁻¹ • t)) = 0
    rw [integral_smul,Measure.integral_comp_smul,h.cancel,smul_zero,smul_zero]
  · intro n t
    have hd : ContDiff ℝ n (fun x => ψ (σ⁻¹*x)) := hu.of_le (by simp)
    have hψ : ContDiff ℝ n ψ := h.smooth.of_le (by simp)
    change ‖iteratedDeriv n (σ⁻¹ • fun x => ψ (σ⁻¹*x)) t‖ ≤ _
    rw [iteratedDeriv_const_smul hd.contDiffAt,iteratedDeriv_comp_const_smul hψ,
      norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity),←mul_assoc,←pow_succ',shrinkJet]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) hl) _)
      ((h.jets _ _).trans (le_abs_self _)) (norm_nonneg _) (by positivity)

theorem rebase_dyadic (hr : 0 < r) (hu : r ≤ a/4) :
    ∃ n : ℕ, ∃ σ : ℝ, a/8 ≤ σ ∧ σ ≤ a/4 ∧ r = σ*(1/2:ℝ)^n := by
  obtain ⟨n,hn,h₁⟩ := exists_nat_pow_near (one_le_div hr |>.mpr hu)
    (by norm_num : (1:ℝ) < 2)
  rw [le_div_iff₀ hr] at hn
  rw [div_lt_iff₀ hr,pow_succ] at h₁
  refine ⟨n,2^n*r,by linarith,hn,?_⟩
  rw [mul_comm ((2:ℝ)^n),mul_assoc,←mul_pow]
  norm_num

#print axioms StreetProfile.shrink
end Flandrin.Graph
