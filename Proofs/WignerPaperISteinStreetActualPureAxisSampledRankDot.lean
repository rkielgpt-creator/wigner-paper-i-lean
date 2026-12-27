module

public import WignerPaperISteinStreetUniformSampledPolynomialRankDot
public import WignerSupplementSymmetricRadialAdjointRecurrenceDot

@[expose] public section
noncomputable section
open Set
open scoped BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot

def boundedPureAxisIndexDot (N : ℕ) (axis : Bool) (n : ℕ) :
    AxisSampleIndexDot Bool N :=
  (axis,⟨min n N,Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- Produce a fixed finite family of vector polynomial certificates
for the *literal original* homogeneous pure words, using the exact
ordinary radial coefficient recurrence of the actual X and Y² curves.
The two pure coefficient families and the normalized bracket live in
the same genuine generated coordinate frame. -/
theorem actual_pure_axis_finite_word_certificates_dot
    {d N : ℕ} {P Q : Type*} (K : Set P)
    (A : P → Bool → ℕ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (L : P → Bool → ℕ → Fin d → ℝ)
    (B : P → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (ad : P → (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (hApply : ∀ p ∈ K, ∀ x y, ad p x y = B p x y)
    (hComm : ∀ p ∈ K, ∀ x y,
      ad p (B p x y) = ad p x * ad p y - ad p y * ad p x)
    (hRad : ∀ p ∈ K, ∀ axis : Bool, FormalRadialAdjointDot (B p) (L p axis)
      (fun n => (A p axis n).toLinearMap))
    (w : Q → PureBigradedBracketWordDot)
    (hDegree : ∀ q, (pureWordDegreeDot (w q)).1+(pureWordDegreeDot (w q)).2 ≤ N) :
    ∃ cert : Q → OrbitVectorPolynomialDot (AxisSampleIndexDot Bool N)
        (AxisSampleIndexDot Bool N) (Fin d → ℝ),
      ∀ q p, p ∈ K → (cert q).eval (actualAxisCoefficientArrayDot (N:=N) (A p) (L p)) =
        pureWordEvalDot (B p) (L p true) (L p false) (w q) := by
  classical
  let a (p : P) := (actualAxisCoefficientArrayDot (N:=N) (A p) (L p)).1
  let v (p : P) := (actualAxisCoefficientArrayDot (N:=N) (A p) (L p)).2
  let C (p : P) (axis : Bool) (n : ℕ) := ad p (L p axis n)
  have hC0 (p : P) (hp : p ∈ K) (axis : Bool) : C p axis 0 = 0 := by
    change ad p (L p axis 0) = 0
    rw [(hRad p hp axis).body_zero,map_zero]
  have hRec (p : P) (hp : p ∈ K) (axis : Bool) (n : ℕ) :
      C p axis n = -(n:ℝ) • A p axis n - ∑ k : Fin n, C p axis k.val * A p axis (n-k.val) := by
    apply actual_ad_coeff_reverse_recurrence_dot (A p axis) (C p axis)
    · exact (hRad p hp axis).adjoint_zero
    · intro k x
      change (k:ℝ) • A p axis k x =
        -(∑ l ∈ Finset.range (k+1), ad p (L p axis l) (A p axis (k-l) x))
      simpa only [hApply p hp, ContinuousLinearMap.coe_coe] using (hRad p hp axis).ode k x
  have hPick (axis : Bool) (p : P) (_hp : p ∈ K) (n : ℕ) (hn : n ≤ N) :
      A p axis n = a p (boundedPureAxisIndexDot N axis n) := by
    change A p axis n = A p axis (min n N)
    rw [min_eq_left hn]
  have hPure (axis : Bool) : ∀ n ≤ N,
      ∃ O : OrbitOperatorPolynomialDot (AxisSampleIndexDot Bool N) (Fin d → ℝ),
      ∃ V : OrbitVectorPolynomialDot (AxisSampleIndexDot Bool N)
          (AxisSampleIndexDot Bool N) (Fin d → ℝ),
        (∀ p ∈ K, O.eval (a p) = ad p (L p axis n)) ∧
        (∀ p ∈ K, V.eval (a p,v p) = L p axis n) := by
    intro n hn
    obtain ⟨O,hO⟩ := actual_ad_coeff_operator_polynomial_dot K a
      (fun p => A p axis) (fun p => C p axis) (boundedPureAxisIndexDot N axis) N
      (hPick axis) (fun p hp => hC0 p hp axis)
      (fun p hp k _ _ => hRec p hp axis k) n hn
    refine ⟨O,orbitVecAtomDot (boundedPureAxisIndexDot N axis n),hO,?_⟩
    intro p _
    change L p axis (min n N) = L p axis n
    rw [min_eq_left hn]
  have hWord (q : Q) : ∃ V : OrbitVectorPolynomialDot (AxisSampleIndexDot Bool N)
      (AxisSampleIndexDot Bool N) (Fin d → ℝ),
      ∀ p ∈ K, V.eval (a p,v p) = pureWordEvalDot (B p) (L p true) (L p false) (w q) := by
    obtain ⟨_,V,_,hV⟩ := actual_pure_word_polynomial_certificates_dot K a v B
      (fun p x => ad p x) (fun p => L p true) (fun p => L p false) N
      hApply hComm (hPure true) (hPure false) (w q) (hDegree q)
    exact ⟨V,hV⟩
  let cert (q : Q) := Classical.choose (hWord q)
  exact ⟨cert,fun q p hp => Classical.choose_spec (hWord q) p hp⟩

/-- Uniform actual sampled rank from the exact radial-adjoint ODE and
literal selected pure-word basis. The selected word can depend on
the actual positive scales; it need only come from the one fixed
finite original word family. The real finite sample mesh and Gram
lower bound do not depend on those scales or on the selected word.
No normalized limit subgroup or arbitrary ambient rank is assumed. -/
theorem actual_pure_axis_sampled_orbit_uniform_rank_dot
    {d N : ℕ} {P Q : Type*} [Fintype Q] (K : Set P)
    (a : P → Bool → ℝ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (v : P → Bool → ℝ → Fin d → ℝ)
    (A : P → Bool → ℕ → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (L : P → Bool → ℕ → Fin d → ℝ)
    (B : P → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (ad : P → (Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
    (hApply : ∀ p ∈ K, ∀ x y, ad p x y = B p x y)
    (hComm : ∀ p ∈ K, ∀ x y,
      ad p (B p x y) = ad p x * ad p y - ad p y * ad p x)
    (hRad : ∀ p ∈ K, ∀ axis : Bool, FormalRadialAdjointDot (B p) (L p axis)
      (fun n => (A p axis n).toLinearMap))
    (w : Q → PureBigradedBracketWordDot)
    (hDegree : ∀ q, (pureWordDegreeDot (w q)).1+(pureWordDegreeDot (w q)).2 ≤ N)
    (hSelected : ∀ p ∈ K, ∀ j : Fin d, ∃ q : Q,
      pureWordEvalDot (B p) (L p true) (L p false) (w q) =
        (Pi.single j (1:ℝ) : Fin d → ℝ))
    {r C R M e : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (he : 0 < e) (hSmall : (d:ℝ)*e < 1)
    (hCoeff : ∀ p ∈ K, ‖actualAxisCoefficientArrayDot (N:=N) (A p) (L p)‖ ≤ R)
    (hField : ∀ p ∈ K, ∀ i : Bool, ∀ t : ℝ, |t| ≤ r →
      ‖a p i t‖ ≤ M ∧ ‖v p i t‖ ≤ M)
    (hRemA : ∀ p ∈ K, ∀ i : Bool, ∀ t : ℝ, |t| ≤ r →
      ‖a p i t-finiteTaylorPolynomialDot (fun n : Fin (N+1) => A p i n.val) t‖ ≤ C*|t|^(N+1))
    (hRemL : ∀ p ∈ K, ∀ i : Bool, ∀ t : ℝ, |t| ≤ r →
      ‖v p i t-finiteTaylorPolynomialDot (fun n : Fin (N+1) => L p i n.val) t‖ ≤ C*|t|^(N+1)) :
    ∃ h c : ℝ, 0 < h ∧ h ≤ 1 ∧ h*((N+1 : ℕ):ℝ) ≤ r ∧ 0 < c ∧
      ∀ p ∈ K, c ≤ sampledOrbitGramDetDot (actualAxisSampleArrayDot (N:=N) (a p) (v p) h) := by
  obtain ⟨cert,hCert⟩ := actual_pure_axis_finite_word_certificates_dot K A L B ad
    hApply hComm hRad w hDegree
  have hExact : ∀ p ∈ K, ∀ j : Fin d, ∃ q : Q, (cert q).eval
      (actualAxisCoefficientArrayDot (N:=N) (A p) (L p)) =
        (Pi.single j (1:ℝ) : Fin d → ℝ) := by
    intro p hp j
    obtain ⟨q,hq⟩ := hSelected p hp j
    exact ⟨q,(hCert q p hp).trans hq⟩
  exact actual_finite_sample_polynomial_rank_uniform_dot K a v A L cert hr hC hM he hSmall
    hCoeff hField hRemA hRemL hExact

#print axioms actual_pure_axis_finite_word_certificates_dot
#print axioms actual_pure_axis_sampled_orbit_uniform_rank_dot

end Wigner.SupplementPV.AnalyticWordControlDot
