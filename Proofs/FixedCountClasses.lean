module
public import FixedCountAddresses

@[expose] public section

/-! Group any finite family of signed scale addresses by its largest
positive and largest negative exponent. The support can be empty. -/

noncomputable section
namespace Flandrin.FixedCount.Difference.Dyadic
open Finset Real Wigner.FixedCount

variable {ι : Type*} [Fintype ι]

def high (c : Code ι) : ℕ := univ.sup fun i => (c.2 i).toNat
def depth (c : Code ι) : ℕ := univ.sup fun i => (-c.2 i).toNat

theorem le_high (c : Code ι) (i : ι) : c.2 i ≤ (high c : ℤ) := by
  have h : (c.2 i).toNat ≤ high c := le_sup (f:=fun j => (c.2 j).toNat) (mem_univ i)
  omega

theorem depth_le (c : Code ι) (i : ι) : -(depth c:ℤ) ≤ c.2 i := by
  have h : (-c.2 i).toNat ≤ depth c := le_sup (f:=fun j => (-c.2 j).toNat) (mem_univ i)
  omega

theorem high_witness [Nonempty ι] {c : Code ι} (hc : 0 < high c) :
    ∃ i, c.2 i = (high c:ℤ) := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (c.2 i).toNat)
  change high c = (c.2 i).toNat at h
  exact ⟨i,by omega⟩

theorem depth_witness [Nonempty ι] {c : Code ι} (hc : 0 < depth c) :
    ∃ i, c.2 i = -(depth c:ℤ) := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (-c.2 i).toNat)
  change depth c = (-c.2 i).toNat at h
  exact ⟨i,by omega⟩

theorem radius_le (c : Code ι) (i : ι) : radius c i ≤ (2:ℝ)^high c := by
  rw [radius,← zpow_natCast]
  exact zpow_le_zpow_right₀ (by norm_num) (le_high c i)

variable {k : ℕ}

theorem class_card (S : Finset (Code (Fin k))) (N a : ℕ)
    (hn : ∀ c ∈ S, high c = N) (ha : ∀ c ∈ S, depth c = a) :
    (S.card:ℝ) ≤ 4^k * ((N:ℝ)+1)^k * ((a:ℝ)+1)^k := by
  have h := signed_box_count (m:=k) (N:=N) (A:=a) (ι:=↥S)
    (fun i => i.val.1) (fun i => i.val.2)
    (fun i j h1 h2 => Subtype.ext (Prod.ext h1 h2))
    (fun i j => by rw [← ha _ i.property];exact depth_le _ _)
    (fun i j => by rw [← hn _ i.property];exact le_high _ _)
  rw [Fintype.card_coe] at h
  exact_mod_cast h

/-- Finite summation with the exact box counts. The common prefactor
is independent of the two extreme levels. -/
theorem sum_classes (S : Finset (Code (Fin k)))
    (f : Code (Fin k) → ℝ) (w : ℕ → ℕ → ℝ) (hw : ∀ N a, 0 ≤ w N a)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ c ∈ S, f c ≤ M * w (high c) (depth c)) :
    ∑ c ∈ S, f c ≤
      M * ∑ N ∈ range (S.sup high + 1), ∑ a ∈ range (S.sup depth + 1),
      4^k * ((N:ℝ)+1)^k * ((a:ℝ)+1)^k * w N a := by
  have hn (c) (hc : c ∈ S) : high c ∈ range (S.sup high + 1) :=
    mem_range_succ_iff.mpr (le_sup (f:=high) hc)
  rw [← sum_fiberwise_of_maps_to hn f,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro N _
  have ha (c) (hc : c ∈ S.filter (fun c => high c = N)) :
      depth c ∈ range (S.sup depth + 1) :=
    mem_range_succ_iff.mpr (le_sup (f:=depth) (mem_filter.mp hc).1)
  rw [← sum_fiberwise_of_maps_to ha f,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let D := (S.filter (fun c => high c = N)).filter (fun c => depth c = a)
  have hd (c) (hc : c ∈ D) : c ∈ S ∧ high c = N ∧ depth c = a := by
    simpa only [D,mem_filter,and_assoc] using hc
  have hs := class_card D N a (fun c hc => (hd c hc).2.1) (fun c hc => (hd c hc).2.2)
  have ht (c) (hc : c ∈ D) : f c ≤ M * w N a := by
    obtain ⟨h1,h2,h3⟩ := hd c hc
    simpa only [h2,h3] using hf c h1
  apply (sum_le_card_nsmul D f (M * w N a) ht).trans
  rw [nsmul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (hw _ _)) hM

def common (k : ℕ) : ℝ := 2^k * (24 * (k:ℝ)^2)

theorem common_nonneg (k : ℕ) : 0 ≤ common k := by unfold common; positivity

theorem common_ge (hk : 1 ≤ k) : 3 * (2:ℝ)^k ≤ common k := by
  have h : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [common,mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem common_exp (hk : 1 ≤ k) : common k ≤ exp (8 * k * log (2*k)) := by
  have hm : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have h2 : 2 ≤ 2 * (k:ℝ) := by linarith
  have h1 : 1 ≤ 2 * (k:ℝ) := by linarith
  have h24 : 24 ≤ (2 * (k:ℝ))^5 :=
    (show (24:ℝ) ≤ 2^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) h2 5)
  calc
    common k ≤ (2 * (k:ℝ))^k * ((2 * (k:ℝ))^5 * (2 * (k:ℝ))^2) := by
      unfold common
      have ht : (k:ℝ) ≤ 2*k := by linarith
      gcongr
    _ ≤ (2 * (k:ℝ))^(8*k) := by
      rw [← pow_add,← pow_add]
      exact pow_le_pow_right₀ h1 (by omega)
    _ = _ := by
      rw [← exp_log (by positivity : 0 < (2*(k:ℝ))^(8*k)),log_pow]
      push_cast
      rfl

#print axioms class_card
#print axioms sum_classes
#print axioms common_exp
end Flandrin.FixedCount.Difference.Dyadic

