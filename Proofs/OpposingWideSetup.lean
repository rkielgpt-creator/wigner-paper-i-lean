module
public import OpposingWideScalar

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set
open Flandrin.OpposingTemporal.Stationary.Low (shear_pos)
open scoped ContDiff

structure Setup (e L c R q K : ℝ) : Prop where
  height : 1 ≤ L
  small : 0 < c
  cap : c ≤ 1/24
  scale : 1 ≤ R
  time : 0 < q
  tight : shearB e*q ≤ c
  ratio : c/8 ≤ K
  large : 4 ≤ R*q

def key (L c R q K : ℝ) : Data :=
  (q,K*q,(R*q)⁻¹,min K (L+1),min (R*q) (4*L/c))

def domain (L c : ℝ) : Set Data :=
  Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) (1/4) ×ˢ Icc (0:ℝ) (1/4) ×ˢ
    Icc (0:ℝ) (L+1) ×ˢ Icc (0:ℝ) (4*L/c)

theorem domain_compact (L c : ℝ) : IsCompact (domain L c) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))

variable {e L c R q K z k : ℝ}

theorem Setup.q_small (s : Setup e L c R q K) : q ≤ 1/24 :=
  (le_mul_of_one_le_left s.time.le (shear_pos e)).trans (s.tight.trans s.cap)

theorem Setup.key_mem (s : Setup e L c R q K) (hu : K*q ≤ 1/4) :
    key L c R q K ∈ domain L c := by
  have hL := zero_lt_one.trans_le s.height
  have hc := s.small
  have hK := lt_of_lt_of_le (by positivity : (0:ℝ)<c/8) s.ratio
  have hR := zero_lt_one.trans_le s.scale
  have hq := s.time
  have h₁ : (R*q)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) s.large
  simp only [key,domain,mem_prod,mem_Icc]
  exact ⟨⟨hq.le,s.q_small.trans (by norm_num)⟩,⟨by positivity,hu⟩,
    ⟨by positivity,h₁⟩,⟨by positivity,min_le_right _ _⟩,⟨by positivity,min_le_right _ _⟩⟩

theorem drift_identity {b q z : ℝ} (hb : 1 ≤ b) :
    q * drift b q z = center b (q*z) - 2 := by
  have hn : 0 < center b (q*z)+2 := by unfold center; positivity
  unfold drift
  rw [← mul_div_assoc,div_eq_iff hn.ne']
  linarith only [center_sq (zero_le_one.trans hb) (τ:=q*z)]

theorem Setup.drift_bound (s : Setup e L c R q K) (hz : z ∈ Icc (1/2:ℝ) 2) :
    |drift (shearB e) q z| ≤ 4*c := by
  have hb := zero_lt_one.trans_le (shear_pos e)
  have hq := s.time
  have hc := s.small
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  have ht := (center_bounds (shear_pos e) (mul_pos hq hz').le).1
  have hn : 0 < center (shearB e) (q*z)+2 := by linarith
  have hh := mul_le_mul s.tight (pow_le_pow_left₀ hz'.le hz.2 2) (sq_nonneg z) hc.le
  unfold drift
  rw [abs_of_pos (by positivity),div_le_iff₀ hn]
  linarith only [hh,mul_le_mul_of_nonneg_left ht hc.le]

theorem Setup.small_time (s : Setup e L c R q K) (hz : z ∈ Icc (1/2:ℝ) 2) :
    shearB e*(q*z)^2 ≤ 1/16 := by
  have hq := s.time
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
  have h := mul_le_mul (s.tight.trans s.cap) s.q_small hq.le (by norm_num)
  rw [mul_pow]
  linarith only [mul_le_mul h (pow_le_pow_left₀ hz'.le hz.2 2)
    (sq_nonneg z) (by norm_num)]

theorem Setup.stamp_range (s : Setup e L c R q K) (hu : K*q ≤ 1/4)
    (hk : |k| ≤ 2) : 1 ≤ 2+K*q*k := by
  have hc := s.small
  have hK := lt_of_lt_of_le (by positivity : (0:ℝ)<c/8) s.ratio
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp hk).1 (mul_pos hK s.time).le
  linarith only [ht,hu]

theorem Setup.active {δ : ℝ} (s : Setup e L c R q K)
    (hz : z ∈ Icc (1/2:ℝ) 2) (hk : 1/2 ≤ |k|)
    (hδ : δ ≤ 1/(16*shearB e)) (ht : |2+K*q*k-center (shearB e) (q*z)| ≤ δ) :
    K*q ≤ 1/4 := by
  have hq := s.time
  have hc := s.small
  have hK := lt_of_lt_of_le (by positivity : (0:ℝ)<c/8) s.ratio
  have hd : δ ≤ 1/16 :=
    hδ.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [shear_pos e]))
  have he : K*q*k = (2+K*q*k-center (shearB e) (q*z)) + q * drift (shearB e) q z := by
    rw [drift_identity (shear_pos e)]
    ring
  have hh := abs_add_le (2+K*q*k-center (shearB e) (q*z)) (q*drift (shearB e) q z)
  rw [← he,abs_mul,abs_of_pos (mul_pos hK hq),abs_mul q,abs_of_pos hq] at hh
  have hd' := mul_le_mul s.q_small ((s.drift_bound hz).trans
    (mul_le_mul_of_nonneg_left s.cap (by norm_num))) (abs_nonneg _) (by norm_num)
  linarith only [hh,ht,hd,hd',mul_le_mul_of_nonneg_left hk (mul_pos hK hq).le]

#print axioms domain_compact
#print axioms Setup.q_small
#print axioms Setup.key_mem
#print axioms drift_identity
#print axioms Setup.drift_bound
#print axioms Setup.small_time
#print axioms Setup.stamp_range
#print axioms Setup.active
end Wigner.Opposing.Tube.Wide
