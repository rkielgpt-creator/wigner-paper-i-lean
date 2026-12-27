module
public import WignerSupplementOneAxisDyadicCotlarDot
public import WignerSupplementOneAxisIntegratedWordDot

@[expose] public section

/-! # Actual finite unweighted line array on regular sphere modes

The actual atom norm is bounded by Q. The exact five-factor
moment after fine cancellation has loss lam. Choose
lam=L θ^(8 distance), θ^328=1/2, so the coarse-chart shift
condition follows for every dyadic distance. If lam is outside
the small threshold, the uniform trivial bound supplies the same
geometric majorant. Two C* steps and the finite Cotlar theorem
then sum ANY finite length without a logarithmic loss. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet Flandrin.Graph Flandrin.Graph.MatrixStreet
  MeasureTheory Set Filter Metric Complex
open scoped Matrix Matrix.Norms.Operator Flandrin.Graph.MatrixStreet ContDiff Topology ENNReal InnerProductSpace ComplexConjugate BigOperators

def lineDyadicScale (a:ℝ) (m j:ℕ) : ℝ := a*(1/2:ℝ)^(m+j)

theorem lineDyadicScale_pos_dot {a:ℝ} (ha:0<a) (m j:ℕ) :
    0<lineDyadicScale a m j:=by unfold lineDyadicScale;positivity

theorem lineDyadicScale_le_dot {a:ℝ} (ha:0≤a) (m j:ℕ) :
    lineDyadicScale a m j≤a:=mul_le_of_le_one_right ha (pow_le_one₀ (by norm_num) (by norm_num))

theorem lineDyadicScale_ratio_dot (a:ℝ) (m:ℕ) {i j:ℕ} (hij:i≤j) :
    lineDyadicScale a m j=lineDyadicScale a m i*(1/2:ℝ)^(j-i) := by
  unfold lineDyadicScale
  rw [mul_assoc,←pow_add]
  congr 2
  omega

theorem lineCross_sq_of_fourth_dot {x B D q:ℝ}
    (hx:0≤x) (hB:1≤B) (hD:0≤D) (hq:0≤q) (hBD:D≤B)
    (h:x^4≤D*q^8) : x≤(B*q)^2 := by
  have hB0:0≤B:=by linarith
  have hB8:B≤B^8:=by
    calc
      B=B*1:=by ring
      _≤B*B^7:=mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hB0
      _=_:=by ring
  have H:(x^2)^2≤(((B*q)^2)^2)^2:=by
    calc
      (x^2)^2=x^4:=by ring
      _≤D*q^8:=h
      _≤B^8*q^8:=mul_le_mul_of_nonneg_right (hBD.trans hB8) (pow_nonneg hq _)
      _=(((B*q)^2)^2)^2:=by ring
  have H':x^2≤((B*q)^2)^2:=le_of_sq_le_sq H (sq_nonneg _)
  exact le_of_sq_le_sq H' (sq_nonneg _)

/-- Exact finite array norm on the open dense subset with both
coordinates nonzero. Boundary compactified modes are handled by
the actual finite strong-continuity theorem separately. -/
theorem lineActualArray_regular_dot (e:ℝ) (he:e≠0) :
    ∃ a:ℝ,∃ ha:0<a,
    ∃ hreg:∀ u∈sphere (0:ℝ×ℝ) 1,∀ t:ℝ,|t|≤a→
      IsUnit (denominator (shearAxis 1 e) (shearAxis 1 (-e)) u t).det,
    ∀ J:ℕ→ℝ,∃ B:ℝ,0≤B∧
    ∀ u:sphere (0:ℝ×ℝ) 1,u.1.1≠0→u.1.2≠0→
    ∀ m n:ℕ,∀ ψ:ℕ→ℝ→ℂ,(hψ:∀ j,StreetBump a J (ψ j))→
      ‖∑ j:Fin n,lineAtomOp e a ha.le hreg u (lineDyadicScale a m j)
        (lineNormalizedBump a (ψ j))
        ((lineNormalizedBump_smooth_dot (hψ j)).continuous.integrable_of_hasCompactSupport
          (lineNormalizedBump_hasCompactSupport_dot ha (hψ j))) false‖≤B := by
  obtain ⟨a,lam₀,L,C,ha,hlam₀,hL,hC,hlam₁,hreg,hM⟩:=lineCrossMoment_bound_dot e he
  refine ⟨a,ha,hreg,?_⟩
  intro J
  let Q:=lineBumpJetBound a J
  have hQ:1≤Q:=lineBumpJetBound_pos_dot a J
  have hQ0:0≤Q:=by linarith
  let θ:=lineCotlarTheta
  have hθ:0<θ:=lineCotlarTheta_pos_dot
  let D:=4*C*Q^5*L+Q^5*L/lam₀
  have hD:0≤D:=by dsimp [D];positivity
  let N:=max 1 (Q^3*D)
  have hN:1≤N:=le_max_left _ _
  let B:=2*N/(1-θ)
  have hB:0≤B:=div_nonneg (mul_nonneg zero_le_two (by linarith)) (sub_nonneg.mpr lineCotlarTheta_lt_one_dot.le)
  refine ⟨B,hB,?_⟩
  intro u hu₀ hu₁ m n ψ hψ
  let β:=fun j=>lineNormalizedBump a (ψ j)
  have hβ(j:ℕ):ContDiff ℝ ∞ (β j):=lineNormalizedBump_smooth_dot (hψ j)
  have hS(j:ℕ)(t:ℝ)(ht:1/2≤|t|):β j t=0:=lineNormalizedBump_support_dot ha (hψ j) ht
  have hI(j:ℕ):Integrable (β j) volume:=(hβ j).continuous.integrable_of_hasCompactSupport
    (lineNormalizedBump_hasCompactSupport_dot ha (hψ j))
  let s:=lineDyadicScale a m
  let P:=fun j inv=>lineAtomOp e a ha.le hreg u (s j) (β j) (hI j) inv
  let T:=fun j:Fin n=>P j false
  have hP(j:ℕ)(inv:Bool):‖P j inv‖≤Q:=
    (lineAtomOp_norm_dot e a ha.le hreg u (s j) (β j) (hI j) inv).trans
      (lineNormalizedBump_integral_norm_dot ha (hψ j))
  have hAdj(j:ℕ):star (P j false)=P j true:=lineAtomOp_adjoint_dot e a ha.le hreg u (s j) (β j) (hI j)
  have hWord(i j:ℕ)(hij:i≤j)(flip inv:Bool):
      ‖lineWordOp e a ha.le hreg u (s i) (β i) (hI i) flip * P j inv‖≤D*θ^(8*(j-i)):=by
    let δ:ℝ:=(1/2:ℝ)^(j-i)
    let lam:=L*θ^(8*(j-i))
    have hδ:δ∈Icc (0:ℝ) 1:=⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hlam:0<lam:=by dsimp [lam];positivity
    have hsij:s j=s i*δ:=lineDyadicScale_ratio_dot a m hij
    by_cases hsmall:lam≤lam₀
    · have hδlam:L*δ≤lam^41:=by
        dsimp [lam,δ,θ]
        rw [mul_pow,lineCotlarTheta_dyadic_dot]
        have hL41:L≤L^41:=by
          calc L=L*1:=by ring
               _≤L*L^40:=mul_le_mul_of_nonneg_left (one_le_pow₀ hL) (by linarith)
               _=_:=by ring
        exact mul_le_mul_of_nonneg_right hL41 (pow_nonneg (by norm_num) _)
      have hnorm:‖lineWordOp e a ha.le hreg u (s i) (β i) (hI i) flip * P j inv‖≤
          4*C*Q^5*lam:=by
        apply lineOperator_norm_of_coeff_dot _ (by positivity)
        intro v w
        have hh := lineWordFine_pairing_dot e a ha.le hreg u (s i) δ (β i) (β j)
          (hβ i) (hS i) (hI i) (hβ j) (hS j) (hI j) flip inv v w
        have hH:=hM u hu₀ hu₁ (s i) (lineDyadicScale_pos_dot ha m i)
          (lineDyadicScale_le_dot ha.le m i) flip inv δ hδ lam hlam hsmall hδlam J
          (ψ i) (ψ j) (hψ i) (hψ j) (lineAmbientTest v w)
          (lineAmbientTest_continuous_dot v w) (‖v‖*‖w‖) (by positivity)
          (lineAmbientTest_bound_dot v w)
        change ‖⟪v,lineWordOp e a ha.le hreg u (s i) (β i) (hI i) flip
          (P j inv w)⟫_ℂ‖≤_
        rw [show P j inv=lineAtomOp e a ha.le hreg u (s i*δ) (β j) (hI j) inv from by
          dsimp [P];rw [hsij],hh]
        exact hH.trans_eq (by ring)
      calc
        _≤4*C*Q^5*lam:=hnorm
        _=4*C*Q^5*L*θ^(8*(j-i)):=by dsimp [lam];ring
        _≤D*θ^(8*(j-i)):=mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity)) (pow_nonneg hθ.le _)
    · have hN':‖lineWordOp e a ha.le hreg u (s i) (β i) (hI i) flip * P j inv‖≤Q^5:=by
        change ‖P i flip*P i (!flip)*P i flip*P i (!flip)*P j inv‖≤_
        calc
          _≤‖P i flip*P i (!flip)*P i flip*P i (!flip)‖*‖P j inv‖:=norm_mul_le _ _
          _≤Q^4*Q:=by
            apply mul_le_mul _ (hP j inv) (norm_nonneg _) (by positivity)
            calc
              _≤‖P i flip*P i (!flip)*P i flip‖*‖P i (!flip)‖:=norm_mul_le _ _
              _≤Q^3*Q:=by
                apply mul_le_mul _ (hP _ _) (norm_nonneg _) (by positivity)
                calc
                  _≤‖P i flip*P i (!flip)‖*‖P i flip‖:=norm_mul_le _ _
                  _≤Q^2*Q:=by
                    apply mul_le_mul _ (hP _ _) (norm_nonneg _) (by positivity)
                    exact (norm_mul_le _ _).trans (by rw [pow_two];gcongr;exact hP _ _;exact hP _ _)
                  _=_:=by ring
              _=_:=by ring
          _=_:=by ring
      calc
        _≤Q^5:=hN'
        _≤Q^5*(lam/lam₀):=by
          have hrat:1≤lam/lam₀:=(one_le_div hlam₀).mpr (le_of_lt (lt_of_not_ge hsmall))
          calc Q^5=Q^5*1:=by ring
               _≤Q^5*(lam/lam₀):=mul_le_mul_of_nonneg_left hrat (by positivity)
        _=(Q^5*L/lam₀)*θ^(8*(j-i)):=by dsimp [lam];ring
        _≤D*θ^(8*(j-i)):=mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity)) (pow_nonneg hθ.le _)
  have hST₀(i j:Fin n)(hij:i.val≤j.val):‖star (T i)*T j‖≤(N*θ^(j.val-i.val))^2:=by
    have hf:=lineFourthPower_cross_dot (T i) (T j)
    have hw:=hWord i j hij false false
    change ‖P i false*P i true*P i false*P i true*P j false‖≤_ at hw
    simp only [←hAdj] at hw
    apply lineCross_sq_of_fourth_dot (norm_nonneg _) hN (mul_nonneg (pow_nonneg hQ0 _) hD)
      (pow_nonneg hθ.le _) (le_max_right _ _)
    calc
      _≤‖T j‖^3*‖(T i*star (T i))*(T i*star (T i))*T j‖:=hf
      _≤Q^3*(D*θ^(8*(j.val-i.val))):=mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (hP _ _) _)
        (by simpa [T,mul_assoc] using hw) (norm_nonneg _) (by positivity)
      _=_:=by rw [←pow_mul];ring
  have hTS₀(i j:Fin n)(hij:i.val≤j.val):‖T i*star (T j)‖≤(N*θ^(j.val-i.val))^2:=by
    have hf:=lineFourthPower_cross_dot (star (T i)) (star (T j))
    simp only [star_star] at hf
    have hw:=hWord i j hij true true
    change ‖P i true*P i false*P i true*P i false*P j true‖≤_ at hw
    simp only [←hAdj] at hw
    apply lineCross_sq_of_fourth_dot (norm_nonneg _) hN (mul_nonneg (pow_nonneg hQ0 _) hD)
      (pow_nonneg hθ.le _) (le_max_right _ _)
    calc
      _≤‖star (T j)‖^3*‖(star (T i)*T i)*(star (T i)*T i)*star (T j)‖:=hf
      _≤Q^3*(D*θ^(8*(j.val-i.val))):=mul_le_mul
        (by rw [show star (T j)=P j true from hAdj j];exact pow_le_pow_left₀ (norm_nonneg _) (hP _ _) _)
        (by simpa [T,mul_assoc] using hw) (norm_nonneg _) (by positivity)
      _=_:=by rw [←pow_mul];ring
  have hST(i j:Fin n):‖star (T i)*T j‖≤(N*θ^(Nat.dist i.val j.val))^2:=by
    by_cases hij:i.val≤j.val
    · rw [show Nat.dist i.val j.val=j.val-i.val by unfold Nat.dist;omega]
      exact hST₀ i j hij
    · rw [show ‖star (T i)*T j‖=‖star (T j)*T i‖ by rw [←norm_star,star_mul,star_star],
        show Nat.dist i.val j.val=i.val-j.val by unfold Nat.dist;omega]
      exact hST₀ j i (by omega)
  have hTS(i j:Fin n):‖T i*star (T j)‖≤(N*θ^(Nat.dist i.val j.val))^2:=by
    by_cases hij:i.val≤j.val
    · rw [show Nat.dist i.val j.val=j.val-i.val by unfold Nat.dist;omega]
      exact hTS₀ i j hij
    · rw [show ‖T i*star (T j)‖=‖T j*star (T i)‖ by rw [←norm_star,star_mul,star_star],
        show Nat.dist i.val j.val=i.val-j.val by unfold Nat.dist;omega]
      exact hTS₀ j i (by omega)
  change ‖∑ i,T i‖≤B
  rcases subsingleton_or_nontrivial LineAmbientH with hs|hn
  · have hz : (∑ i,T i)=0:=by apply ContinuousLinearMap.ext; intro w; exact hs.elim _ _
    rw [hz,norm_zero]
    exact hB
  exact lineFiniteCotlar_geometric_dot T (by linarith : 0≤N) hST hTS

#print axioms lineDyadicScale_ratio_dot
#print axioms lineCross_sq_of_fourth_dot
#print axioms lineActualArray_regular_dot
end Wigner.SupplementLine
end
