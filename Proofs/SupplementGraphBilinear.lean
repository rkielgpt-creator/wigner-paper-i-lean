module
public import SupplementGraphExtend

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

def coeff (s : Phase d) := weight (param s)

theorem coeff_add (s t : Phase d) (p : Mode d) :
    coeff (s+t) p = coeff s p + coeff t p := by
  simp only [coeff,weight,param,classicalParam,Function.comp_apply,Pi.add_apply,
    map_add,map_mul,ofReal_add]
  split <;> ring

theorem coeff_scale (s : Phase d) (c : ℝ) (p : Mode d) :
    coeff (c • s) p = (c:ℂ) * coeff s p := by
  simp only [coeff,weight,param,classicalParam,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    map_add,map_mul,ofReal_mul,conj_ofReal]
  split <;> ring

def bil (hd : 0 < d) : Phase d →ₗ[ℝ] Phase d →ₗ[ℝ] End d where
  toFun s :=
    { toFun := fun t => pair hd (coeff s) (coeff t)
      map_add' := by
        intro t u
        simp only [pair,coeff_add,mul_add,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro c t
        simp only [pair,coeff_scale,RingHom.id_apply,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro p _
        apply Finset.sum_congr rfl
        intro q _
        rw [mul_left_comm, mul_smul, Complex.coe_smul] }
  map_add' := by
    intro s u
    apply LinearMap.ext
    intro t
    change pair hd (coeff (s+u)) (coeff t) = pair hd (coeff s) (coeff t) +
      pair hd (coeff u) (coeff t)
    simp only [pair,coeff_add,add_mul,add_smul,Finset.sum_add_distrib]
  map_smul' := by
    intro c s
    apply LinearMap.ext
    intro t
    change pair hd (coeff (c • s)) (coeff t) = c • pair hd (coeff s) (coeff t)
    simp only [pair,coeff_scale,mul_assoc,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_smul,Complex.coe_smul]

def phi (hd : 0 < d) : Mat d →ₗ[ℝ] End d where
  toFun A := (-1/4:ℂ) • ∑ i, ∑ j, A i j • bil hd (basis i) (basis j)
  map_add' := by
    intro A B
    simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib,smul_add]
  map_smul' := by
    intro c A
    rw [RingHom.id_apply,smul_comm c]
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,mul_smul]

theorem expand (s : Phase d) : s = ∑ i, s i • basis i := by
  funext j
  simp [basis,Finset.sum_apply, Pi.single_apply]

theorem phi_square (hd : 0 < d) (s : Phase d) :
    phi hd (Matrix.vecMulVec s s) = (-1/4:ℂ) • square hd s := by
  change _ = (-1/4:ℂ) • bil hd s s
  conv => rhs; rw [expand s]
  simp only [phi,LinearMap.coe_mk,AddHom.coe_mk,Matrix.vecMulVec_apply,
    map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg ((-1/4:ℂ) • ·) (smul_comm _ _ _)

#print axioms phi_square
end Flandrin.Graph
