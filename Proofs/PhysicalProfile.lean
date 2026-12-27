module
public import FlatPhysical
public import ShellVolume
public import ShellHopf
public import TorusFiber
public import ShellCauchy

@[expose] public section
namespace Flandrin
open Real Complex Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
def crossScale (d k:ℕ):ℝ:=Real.pi⁻¹^d*Real.sqrt ((2:ℝ)^k/(k.factorial:ℝ))*(Real.sqrt ((degreeShell d k).card:ℝ))⁻¹
theorem gaussian_round {d:ℕ} (x:PhaseX d):gaussianFactor (qCoord x) (pCoord x)=(Real.exp (-(roundEnergy x)):ℂ):=by
  unfold gaussianFactor roundEnergy quadraticWindow
  rw [←Complex.ofReal_prod,←Real.exp_sum]
  congr 2;rw [←Finset.sum_neg_distrib];apply sum_congr rfl;intro i _;simp [qCoord,pCoord];ring
theorem sign_cross_real {d k:ℕ} (ϵ:(Fin d→ℕ)→ℝ) (x:PhaseX d):
 (wignerPhase (signState k ϵ) (physicalHermite (0:Fin d→ℕ)) x).re =
 crossScale d k *Real.exp (-(roundEnergy x))*(signedShell k ϵ (phaseZ x)).re := by
  have hc:∀α,normalizedSigns k ϵ α=(Real.sqrt ((degreeShell d k).card:ℝ):ℂ)⁻¹*(ϵ α:ℂ):=by
    intro α;simp [normalizedSigns,div_eq_mul_inv,mul_comm]
  have he: (∑α∈degreeShell d k,normalizedSigns k ϵ α*conj (shellMon α (phaseZ x))) =
    (Real.sqrt ((degreeShell d k).card:ℝ):ℂ)⁻¹*conj (signedShell k ϵ (phaseZ x)) :=by
    unfold signedShell;rw [map_sum,Finset.mul_sum];apply sum_congr rfl;intro α _
    rw [hc,map_mul,Complex.conj_ofReal];ring
  rw [signState,shell_wigner_polynomial,gaussian_round]
  change (_*∑α∈degreeShell d k,normalizedSigns k ϵ α*conj (shellMon α (phaseZ x))).re=_
  rw [he]
  simp only [crossScale,←Complex.ofReal_inv,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,zero_mul,sub_zero]
  ring
theorem phaseZ_turn {d:ℕ} (x:PhaseX d): phaseZ (hopfTurn d x)=fun i=>I*phaseZ x i :=by
  funext i
  simp only [phaseZ,classicalParam,qCoord,pCoord,hopfTurn_pair,Complex.ofReal_neg]
  ring_nf <;> simp [Complex.I_sq] <;> ring
theorem quartic_subsequence (j:ℕ): (I:ℂ)^(4*j+2)= -1 :=by
  rw [pow_add,pow_mul,show (I:ℂ)^4=1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq];norm_num,one_pow,one_mul,Complex.I_sq]
theorem profile_odd {d:ℕ} (j:ℕ) (ϵ:(Fin d→ℕ)→ℝ) (h:ℝ→ℝ) (x:PhaseX d):
 h (roundEnergy (hopfTurn d x))*(signedShell (4*j+2) ϵ (phaseZ (hopfTurn d x))).re=
 -(h (roundEnergy x)*(signedShell (4*j+2) ϵ (phaseZ x)).re) := by
  rw [show roundEnergy (hopfTurn d x)=roundEnergy x by
      unfold roundEnergy quadraticWindow;apply sum_congr rfl;intro i _;rw [hopfTurn_pair];simp [add_comm],
      phaseZ_turn,signed_homogeneous,quartic_subsequence];simp
#print axioms sign_cross_real
#print axioms profile_odd
end
end Flandrin