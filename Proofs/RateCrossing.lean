module
public import RateOptimizers

@[expose] public section

/-!
Single crossing for the sharp subcritical rate. In time r=t+s write
Y=exp(-2s), X=exp(-2r). The difference of the two payoffs times 1-X^2
is a concave quadratic in X. Comparison of the maximizing trials then
gives uniqueness without differentiating either value function.
-/

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology

def K (s : ℝ) := (1 - E s)^2 / E s
def crossPay (s : ℝ) := payoff (1 - E s) (K s) (-1)
def diagPay := payoff (1/2) 1 1
def C (s : ℝ) := envelope (crossPay s) s
def halfJ := envelope diagPay 0
def A (s : ℝ) := marginal 1 1 (2*s)
def D (s x : ℝ) := C s x - halfJ x

theorem diag_adm : Admissible 1 1 0 :=
  ⟨by norm_num, by norm_num, le_rfl, fun t _ => by linarith [E_pos t]⟩

variable {s x y p r : ℝ}

theorem cross_adm (hs : 0 < s) : Admissible (K s) (-1) s := by
  refine ⟨div_pos (pow_pos (sub_pos.mpr (E_small hs)) _) (E_pos _), by norm_num,
    hs.le, ?_⟩
  intro t ht
  linarith [E_small (hs.trans_le ht)]

theorem A_pos (s : ℝ) : 0 < A s := by
  unfold A marginal
  have := E_pos (2*s)
  positivity

theorem C_zero (hs : 0 < s) : C s 0 = 1 - E s :=
  env_zero ((cross_adm hs).bound _) hs.le (payoff_lim _ _ _)

theorem halfJ_zero : halfJ 0 = 1/2 :=
  env_zero (diag_adm.bound _) le_rfl (payoff_lim _ _ _)

theorem D_cont (hs : 0 < s) : ContinuousOn (D s) (Ici 0) :=
  (env_cont ((cross_adm hs).bound _) hs.le).sub (env_cont (diag_adm.bound _) le_rfl)

theorem E_double (s : ℝ) : E (2*s) = E s ^ 2 := by
  rw [show 2*s = s+s by ring]
  unfold E
  rw [mul_add,exp_add,sq]

theorem bdy (hs : 0 < s) : marginal (K s) (-1) s = 2 := by
  have h := E_pos s
  have h' := sub_pos.mpr (E_small hs)
  unfold marginal K
  rw [neg_one_mul, ← sub_eq_add_neg]
  field_simp

theorem C_opt (hs : 0 < s) (hx : 0 < x) (ha : x ≤ A s) :
    ∃ t > s, marginal (K s) (-1) t = x ∧ C s x = crossPay s t - x*t := by
  have hlt : x < marginal (K s) (-1) s := by
    rw [bdy hs]
    have h := diag_adm.decr le_rfl (show 0 < 2*s by positivity)
    unfold A at ha
    simp only [marginal,E_zero] at h ha
    linarith
  obtain ⟨t,ht,he⟩ := (cross_adm hs).solve le_rfl hx hlt.le
  exact ⟨t,lt_of_le_of_ne ht (by intro h; subst t; exact hlt.ne he.symm),he,
    (cross_adm hs).opt _ ht he⟩

theorem J_opt (hs : 0 < s) (hx : 0 < x) (ha : x ≤ A s) :
    ∃ t ≥ 2*s, marginal 1 1 t = x ∧ halfJ x = diagPay t - x*t := by
  have hu : 0 ≤ 2*s := by positivity
  obtain ⟨t,ht,he⟩ := diag_adm.solve hu hx ha
  exact ⟨t,ht,he,diag_adm.opt _ (hu.trans ht) he⟩

def poly (s z : ℝ) := 1/2 - E s + (1-K s)*z - (3/2-E s+K s)*z^2

theorem poly_pay {t : ℝ} (ht : 0 < t) (s : ℝ) :
    poly s (E t) = (crossPay s t - diagPay t) * ((1-E t)*(1+E t)) := by
  have h := sub_pos.mpr (E_small ht)
  have h' := E_pos t
  unfold poly crossPay diagPay payoff
  rw [neg_one_mul,← sub_eq_add_neg,one_mul]
  field_simp
  ring

theorem poly_top (hs : 0 < s) : 0 < poly s (E (2*s)) := by
  have h := E_pos s
  have he : poly s (E (2*s)) = (1-E s)^4/2 := by
    rw [E_double]
    unfold poly K
    field_simp
    ring
  rw [he]
  exact div_pos (pow_pos (sub_pos.mpr (E_small hs)) _) (by norm_num)

theorem poly_middle (hs : 0 < s) {a b c : ℝ} (hab : a < b) (hbc : b ≤ c)
    (ha : 0 ≤ poly s a) (hc : 0 < poly s c) : 0 < poly s b := by
  have hv : 0 < 3/2 - E s + K s := by
    linarith only [E_small hs,(cross_adm hs).pos]
  have hh : (c-a)*poly s b = (c-b)*poly s a + (b-a)*poly s c +
      (3/2 - E s + K s)*(c-b)*(b-a)*(c-a) := by unfold poly; ring
  have h1 := sub_pos.mpr (hab.trans_le hbc)
  have h2 := sub_pos.mpr hab
  have h3 := sub_nonneg.mpr hbc
  have h4 : 0 < (c-a)*poly s b := by
    rw [hh]
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg h3 ha)
      (mul_pos h2 hc)) (by positivity)
  exact pos_of_mul_pos_right h4 h1.le

theorem poly_factor {t : ℝ} (ht : 0 < t) : 0 < (1-E t)*(1+E t) :=
  mul_pos (sub_pos.mpr (E_small ht)) (by linarith [E_pos t])

theorem D_top (hs : 0 < s) : 0 < D s (A s) := by
  have hu : 0 < 2*s := by positivity
  have h := poly_top hs
  rw [poly_pay hu] at h
  have h' := pos_of_mul_pos_left h (poly_factor hu).le
  have hJ : halfJ (A s) = diagPay (2*s) - A s * (2*s) := diag_adm.opt _ hu.le rfl
  have hC : crossPay s (2*s) - A s * (2*s) ≤ C s (A s) :=
    trial ((cross_adm hs).bound _) hs.le (A_pos _).le (by linarith)
  unfold D
  linarith only [h',hJ,hC]

end Wigner.Fock.Rate

noncomputable section
namespace Wigner.Fock.Rate
open Real Set Filter Topology

variable {s x y : ℝ}

/-- The gap can cross zero only once on the prescribed interval. -/
theorem single (hs : 0 < s) (hx : 0 < x) (hxy : x < y) (ha : y ≤ A s)
    (hd : 0 ≤ D s x) : 0 < D s y := by
  obtain ⟨r,hr,_,hrx⟩ := C_opt hs hx (hxy.le.trans ha)
  obtain ⟨p,hp,hpy,hpy'⟩ := J_opt hs (hx.trans hxy) ha
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := hs.trans hr
  have hu : diagPay r - x*r ≤ halfJ x := trial (diag_adm.bound _) le_rfl hx.le hr0.le
  have hpr : 0 ≤ poly s (E r) := by
    rw [poly_pay hr0]
    apply mul_nonneg _ (poly_factor hr0).le
    unfold D at hd
    linarith only [hu,hrx,hd]
  rcases lt_or_ge p r with h|h
  · have hh := poly_middle hs (E_anti h) (E_anti.antitone hp) hpr (poly_top hs)
    rw [poly_pay hp0] at hh
    have hh' := pos_of_mul_pos_left hh (poly_factor hp0).le
    have hc : crossPay s p - y*p ≤ C s y :=
      trial ((cross_adm hs).bound _) hs.le (hx.trans hxy).le (by linarith)
    unfold D
    linarith only [hh',hpy',hc]
  · obtain ⟨q,hq,hqx,hqx'⟩ := J_opt hs hx (hxy.le.trans ha)
    have hpq : p ≠ q := by intro e; subst q; exact hxy.ne (hqx.symm.trans hpy)
    have hv : diagPay p - x*p < diagPay q - x*q :=
      diag_adm.strict _ (by linarith) hp0.le hqx hpq
    have hc : crossPay s r - y*r ≤ C s y :=
      trial ((cross_adm hs).bound _) hs.le (hx.trans hxy).le hr.le
    unfold D at *
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy.le) (sub_nonneg.mpr h),
      hpy',hqx',hv,hrx,hd,hc]

theorem crossing (hs : 0 < s) (he : 1/2 < E s) :
    ∃! x, x ∈ Ioo 0 (A s) ∧ D s x = 0 := by
  have h0 : D s 0 < 0 := by
    rw [D,C_zero hs,halfJ_zero]; linarith
  have h1 := D_top hs
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc (A_pos s).le
    ((D_cont hs).mono (Icc_subset_Ici_self)) (show (0:ℝ) ∈ Icc (D s 0) (D s (A s))
      from ⟨h0.le,h1.le⟩)
  have hh : x ∈ Ioo 0 (A s) :=
    ⟨lt_of_le_of_ne hx.1 (by intro e; subst x; exact h0.ne hx'),
     lt_of_le_of_ne hx.2 (by intro e; subst x; exact h1.ne' hx')⟩
  refine ⟨x,⟨hh,hx'⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  rcases lt_trichotomy y x with h|h|h
  · exact False.elim ((single hs hy.1 h hx.2 hy'.ge).ne' hx')
  · exact h
  · exact False.elim ((single hs hh.1 h hy.2.le hx'.ge).ne' hy')

theorem truncation (hs : 0 < s) (hx : 0 < x) (hd : D s x = 0)
    (hy : y ∈ Icc 0 (A s)) : min (halfJ y) (halfJ x) ≤ C s y := by
  rcases lt_or_ge x y with h|h
  · have hh := single hs hx h hy.2 hd.ge
    exact (min_le_left _ _).trans (sub_pos.mp hh).le
  · have hh : C s x ≤ C s y := env_anti ((cross_adm hs).bound _) hs.le hy.1 h
    exact (min_le_right _ _).trans ((sub_eq_zero.mp hd).ge.trans hh)

theorem strict_bounds (hs : 0 < s) (hx : x ∈ Ioo 0 (A s)) (hd : D s x = 0) :
    0 < halfJ x ∧ halfJ x < 1 - E s := by
  obtain ⟨p,hp,hpx,hpx'⟩ := J_opt hs hx.1 hx.2.le
  obtain ⟨t,ht,_,htx⟩ := C_opt hs hx.1 hx.2.le
  have hp0 : 0 < p := by linarith
  have hj : diagPay 0 - x*0 < diagPay p - x*p :=
    diag_adm.strict _ hp0.le le_rfl hpx hp0.ne
  have hj0 : diagPay 0 = 0 := by norm_num [diagPay,payoff]
  have hc : crossPay s t ≤ 1-E s := (cross_adm hs).bound _ _ ht.le
  unfold D at hd
  constructor
  · linarith only [hpx',hj,hj0]
  · linarith only [htx,hd,hc,mul_pos hx.1 (hs.trans ht)]

end Wigner.Fock.Rate
