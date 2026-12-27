module
public import Mathlib.Data.Nat.Dist
public import WignerSupplementOneAxisWordGuardDot
public import WignerSteinStreetFiniteCotlarDot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-! # Actual fourth-power transfer and finite geometric Cotlar rows

A single fine factor after four contiguous coarse factors suffices.
For A coarse and B fine the C*-identity is applied twice:
‖A* B‖⁴ ≤ ‖B‖³ ‖(A A*)² B‖. Hence a moment loss λ becomes
a fourth-root cross-norm loss; the square-root Cotlar weights
decay geometrically at exponent 1/328. -/
noncomputable section
namespace Wigner.SupplementLine
open WignerPaperISteinStreet
open scoped BigOperators

theorem lineFourthPower_cross_dot {R:Type*} [NormedRing R] [StarRing R]
    [CStarRing R] (A B:R) :
    ‖star A*B‖^4≤‖B‖^3*‖(A*star A)*(A*star A)*B‖ := by
  have h1:‖star A*B‖^2≤‖B‖*‖(A*star A)*B‖:=by
    rw [sq,←CStarRing.norm_star_mul_self]
    simpa only [star_mul,star_star,mul_assoc,norm_star] using
      (norm_mul_le (star B) ((A*star A)*B))
  have h2:‖(A*star A)*B‖^2≤‖B‖*‖(A*star A)*(A*star A)*B‖:=by
    rw [sq,←CStarRing.norm_star_mul_self]
    simpa only [star_mul,star_star,mul_assoc,norm_star] using
      (norm_mul_le (star B) ((A*star A)*(A*star A)*B))
  calc
    _≤(‖B‖*‖(A*star A)*B‖)^2:=by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) h1 _
    _=‖B‖^2*‖(A*star A)*B‖^2:=by ring
    _≤‖B‖^2*(‖B‖*‖(A*star A)*(A*star A)*B‖):=
      mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _=_:=by ring

def lineCotlarTheta:ℝ := (1/2:ℝ)^(1/328:ℝ)

theorem lineCotlarTheta_pos_dot : 0<lineCotlarTheta := Real.rpow_pos_of_pos (by norm_num) _
theorem lineCotlarTheta_lt_one_dot : lineCotlarTheta<1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

theorem lineCotlarTheta_pow_dot : lineCotlarTheta^328=(1/2:ℝ) := by
  unfold lineCotlarTheta
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤1/2)]
  norm_num

theorem lineCotlarTheta_dyadic_dot (n:ℕ) :
    (lineCotlarTheta^(8*n))^41=(1/2:ℝ)^n := by
  rw [←pow_mul,show 8*n*41=328*n by omega,pow_mul,lineCotlarTheta_pow_dot]

theorem lineCotlarTheta_row_dot (n:ℕ) (j:Fin n) :
    (∑ i:Fin n,lineCotlarTheta^(Nat.dist j.val i.val))≤2/(1-lineCotlarTheta) := by
  let θ:=lineCotlarTheta
  have ht0:0≤θ:=lineCotlarTheta_pos_dot.le
  have ht1:θ<1:=lineCotlarTheta_lt_one_dot
  have hsum:Summable (fun k:ℕ=>θ^k):=summable_geometric_of_lt_one ht0 ht1
  have hts:(∑' k:ℕ,θ^k)=1/(1-θ):=by rw [tsum_geometric_of_lt_one ht0 ht1,one_div]
  let S:Finset (Fin n):=Finset.univ.filter (fun i=>i.val≤j.val)
  let T:Finset (Fin n):=Finset.univ.filter (fun i=>¬i.val≤j.val)
  have hS:∑ i∈S,θ^(Nat.dist j.val i.val)≤1/(1-θ):=by
    have hinj:Set.InjOn (fun i:Fin n=>j.val-i.val) (↑S:Set (Fin n)) := by
      intro i hi k hk h
      have hi':i.val≤j.val:=(Finset.mem_filter.mp hi).2
      have hk':k.val≤j.val:=(Finset.mem_filter.mp hk).2
      dsimp only at h
      apply Fin.ext
      omega
    calc
      _=∑ i∈S,θ^(j.val-i.val):=by
        apply Finset.sum_congr rfl
        intro i hi
        have hi':i.val≤j.val:=(Finset.mem_filter.mp hi).2
        congr 1
        unfold Nat.dist
        omega
      _=∑ k∈S.image (fun i=>j.val-i.val),θ^k:=(Finset.sum_image hinj).symm
      _≤∑' k:ℕ,θ^k:=hsum.sum_le_tsum _ (fun k _=>pow_nonneg ht0 _)
      _=_:=hts
  have hT:∑ i∈T,θ^(Nat.dist j.val i.val)≤1/(1-θ):=by
    have hinj:Set.InjOn (fun i:Fin n=>i.val-j.val) (↑T:Set (Fin n)) := by
      intro i hi k hk h
      have hi' : j.val ≤ i.val:=le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
      have hk' : j.val≤k.val:=le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hk).2)
      dsimp only at h
      apply Fin.ext
      omega
    calc
      _=∑ i∈T,θ^(i.val-j.val):=by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : j.val ≤ i.val:=le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)
        congr 1
        unfold Nat.dist
        omega
      _=∑ k∈T.image (fun i=>i.val-j.val),θ^k:=(Finset.sum_image hinj).symm
      _≤∑' k:ℕ,θ^k:=hsum.sum_le_tsum _ (fun k _=>pow_nonneg ht0 _)
      _=_:=hts
  change (∑ i:Fin n,θ^(Nat.dist j.val i.val))≤_
  rw [←Finset.sum_filter_add_sum_filter_not _ (fun i:Fin n=>i.val≤j.val)]
  exact (add_le_add hS hT).trans_eq (by rw [←add_div];norm_num [θ])

theorem lineFiniteCotlar_geometric_dot {R:Type*} [NormedRing R] [StarRing R]
    [CStarRing R] [NormOneClass R] {n:ℕ} (T:Fin n→R) {B:ℝ} (hB:0≤B)
    (hST:∀ i j,‖star (T i)*T j‖≤(B*lineCotlarTheta^(Nat.dist i.val j.val))^2)
    (hTS:∀ i j,‖T i*star (T j)‖≤(B*lineCotlarTheta^(Nat.dist i.val j.val))^2) :
    ‖∑ i,T i‖≤2*B/(1-lineCotlarTheta) := by
  apply finite_cotlar_stein T (fun i j=>B*lineCotlarTheta^(Nat.dist i.val j.val))
    _ (div_nonneg (mul_nonneg zero_le_two hB) (sub_nonneg.mpr lineCotlarTheta_lt_one_dot.le))
    (fun _ _=>mul_nonneg hB (pow_nonneg lineCotlarTheta_pos_dot.le _)) _ hST hTS
  intro i
  rw [←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (lineCotlarTheta_row_dot n i) hB).trans_eq (by ring)

#print axioms lineFourthPower_cross_dot
#print axioms lineCotlarTheta_pow_dot
#print axioms lineCotlarTheta_dyadic_dot
#print axioms lineCotlarTheta_row_dot
#print axioms lineFiniteCotlar_geometric_dot
end Wigner.SupplementLine
end
