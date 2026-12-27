module
public import HermiteShellSpace
public import ShellKernel
public import ShellSize

@[expose] public section
namespace Flandrin
open Finset Real Complex
open scoped ComplexInnerProductSpace
noncomputable section
def normalizedSigns {d:ℕ} (k:ℕ) (ϵ:(Fin d→ℕ)→ℝ) (α:Fin d→ℕ):ℂ :=
 ((ϵ α/Real.sqrt ((degreeShell d k).card:ℝ):ℝ):ℂ)
def signState {d:ℕ} (k:ℕ) (ϵ:(Fin d→ℕ)→ℝ):PhysicalH d:=
 hermiteSuperposition (degreeShell d k) (normalizedSigns k ϵ)
theorem signState_norm {d:ℕ} (k:ℕ) (ϵ:(Fin (d+1)→ℕ)→ℝ) (he:∀i,ϵ i=1 ∨ ϵ i= -1):
 ‖signState k ϵ‖=1 := by
  let s:=degreeShell (d+1) k
  have hM:0<(s.card:ℝ):=by exact_mod_cast shell_card_pos d k
  have hr:0<Real.sqrt (s.card:ℝ):= Real.sqrt_pos.mpr hM
  have hc(α:Fin (d+1)→ℕ):‖normalizedSigns k ϵ α‖^2=(s.card:ℝ)⁻¹ := by
    change ‖((ϵ α/Real.sqrt (s.card:ℝ):ℝ):ℂ)‖^2=_
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt hM.le]
    rcases he α with h|h <;> simp [h]
  have h:=superposition_norm_sq s (normalizedSigns k ϵ)
  change ‖signState k ϵ‖^2=∑α∈s,‖normalizedSigns k ϵ α‖^2 at h
  simp_rw [hc] at h
  simp [Finset.sum_const,nsmul_eq_mul,hM.ne'] at h
  rcases h with h|h
  · exact h
  · linarith [norm_nonneg (signState k ϵ)]
theorem vacuum_shell_orthogonal {d k:ℕ} (hk:0<k) (v:(Fin d→ℕ)→ℂ) :
 ⟪physicalHermite (0:Fin d→ℕ),hermiteSuperposition (degreeShell d k) v⟫=0 := by
  classical
  unfold hermiteSuperposition;rw [inner_sum];apply Finset.sum_eq_zero;intro α hα
  have hn: (0:Fin d→ℕ)≠α := by
    intro h;subst α
    have H := (Finset.mem_piAntidiag.mp hα).1
    have : (0:ℕ)=k := by simpa using H
    omega
  rw [inner_smul_right,hermite_inner,ite_eq_right hn,mul_zero]
#print axioms signState_norm
#print axioms vacuum_shell_orthogonal
end
end Flandrin