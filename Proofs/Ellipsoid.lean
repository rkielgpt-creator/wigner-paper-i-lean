module
public import Bargmann
public import Compress
public import ModeCompare

@[expose] public section
namespace Flandrin
open Complex MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
def vacuumMass {d:ℕ} (a:Fin d→ℝ) (R:ℝ) := modeCDF (fun _=>0) a R
theorem vacuum_nonneg {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    0≤vacuumMass a R := (abs_nonneg _).trans (mode_vacuum_dominates (fun _=>0) a ha R hR)
def modesAt {d:ℕ} (a:Fin d→ℝ) (R:ℝ) (k:Fin d→ℕ) := modeCDF k a R
def ellipsoidDiag {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    PhysicalH (d+1) →L[ℂ] PhysicalH (d+1) :=
  compressDiag (bargmann (d+1)) (modesAt a R) (vacuumMass a R) (vacuum_nonneg a ha R hR)
    (fun k=>mode_vacuum_dominates k a ha R hR)
theorem vacuum_fock_zero {d:ℕ} (k:Fin d→ℕ) (hk:k≠0) :
    bargmann d (packetLp (0:Fin d→ℂ)) k=0 := by
  rw [bargmann_packet]; unfold scaledFeature
  change (Real.sqrt (gramMass d):ℂ) * feature (fun _=>0) k=0
  rw [feature_vacuum]
  change k≠(fun _:Fin d=>0) at hk
  rw [lp.single_apply_ne _ _ _ hk,mul_zero]
theorem vacuum_fock_main (d:ℕ) :
    bargmann d (packetLp (0:Fin d→ℂ)) 0≠0 := by
  rw [bargmann_packet]; unfold scaledFeature
  change (Real.sqrt (gramMass d):ℂ) * feature (fun _=>0) 0≠0
  change (Real.sqrt (gramMass d):ℂ)*gammaCoeff (fun _=>0) (fun _=>0)≠0
  simp only [gammaCoeff,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,Real.sqrt_one,Complex.ofReal_one,one_mul,Finset.prod_const_one,mul_one]
  exact_mod_cast (Real.sqrt_pos.mpr (gramMass_pos d)).ne'
theorem vacuumLp_nonzero (d:ℕ) : packetLp (0:Fin d→ℂ)≠0 := by
  intro h; have hh:=vacuum_fock_main d; rw [h,(bargmann d).map_zero] at hh
  exact hh rfl
theorem ellipseDiag_vacuum {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    ellipsoidDiag a ha R hR (packetLp 0)=(vacuumMass a R:ℂ)•packetLp 0 :=
  compress_vacuum _ _ _ _ _ 0 rfl _ (fun i hi=>vacuum_fock_zero i hi)
theorem ellipseDiag_norm {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    ‖ellipsoidDiag a ha R hR‖=vacuumMass a R :=
  compress_norm _ _ _ _ _ 0 rfl _ (vacuumLp_nonzero _) (fun i hi=>vacuum_fock_zero i hi)
theorem ellipseDiag_unique {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R)
    (f:PhysicalH (d+1)) (hf:‖ellipsoidDiag a ha R hR f‖=vacuumMass a R * ‖f‖) :
    ∃c:ℂ,f=c•packetLp (0:Fin (d+1)→ℂ) := by
  apply compress_unique _ _ _ _ _ 0 _ _ (fun k hk=>vacuum_fock_zero k hk) (vacuum_fock_main _) f hf
  intro k hk; apply strict_excited_cdf _ _ _ ha _ hR
  change k≠(fun _=>0) at hk
  obtain ⟨i,hi⟩ : ∃i,k i≠0 := by
    by_contra! H; apply hk; exact funext H
  exact ⟨i,Nat.pos_of_ne_zero hi⟩
#print axioms ellipseDiag_norm
#print axioms ellipseDiag_unique
end
end Flandrin
