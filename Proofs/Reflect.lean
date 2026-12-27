module
public import PacketSpace
public import WignerBound
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
abbrev Xspace (d:ℕ) := Fin d→ℝ
def reflectAt {d:ℕ} (q x:Xspace d) := (2:ℝ)•q-x
theorem reflect_preserving {d:ℕ} (q:Xspace d) :
    MeasurePreserving (reflectAt q) volume volume := volume.measurePreserving_sub_left ((2:ℝ)•q)
def packetPhase {d:ℕ} (q p x:Xspace d) : ℂ :=
    Complex.exp (∑i,-(I*(2*((x i:ℂ)-q i))*(p i)))
theorem packetPhase_unit {d:ℕ} (q p x:Xspace d) : ‖packetPhase q p x‖=1 := by
  simp [packetPhase,Complex.norm_exp,Complex.re_sum,Complex.mul_re]
def twistFunc {d:ℕ} (q p:Xspace d) (g:PhysicalH d) (x:Xspace d) := conj (packetPhase q p x)*g x
theorem twist_mem {d:ℕ} (q p:Xspace d) (g:PhysicalH d) : MemLp (twistFunc q p g) 2 volume := by
  apply (memLp_congr_norm _ (Lp.memLp g).aestronglyMeasurable _).mpr (Lp.memLp g)
  · exact ((by unfold packetPhase; fun_prop : Continuous (fun x=>conj (packetPhase q p x))).stronglyMeasurable.mul (Lp.stronglyMeasurable g)).aestronglyMeasurable
  · exact Eventually.of_forall (fun x=>by simp [twistFunc,packetPhase_unit])
def twist {d:ℕ} (q p:Xspace d) (g:PhysicalH d) : PhysicalH d := (twist_mem q p g).toLp _
theorem twist_ae {d:ℕ} (q p:Xspace d) (g:PhysicalH d) : twist q p g =ᵐ[volume] twistFunc q p g := (twist_mem q p g).coeFn_toLp
def twistIso {d:ℕ} (q p:Xspace d) : PhysicalH d→ₗᵢ[ℂ]PhysicalH d where
  toFun := twist q p
  map_add' g h := by
    apply Lp.ext
    filter_upwards [twist_ae q p (g+h),twist_ae q p g,twist_ae q p h,Lp.coeFn_add g h,Lp.coeFn_add (twist q p g) (twist q p h)] with x h1 h2 h3 h4 h5
    rw [h1,h5,Pi.add_apply,h2,h3]; simp only [twistFunc,h4,Pi.add_apply,mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [twist_ae q p (c•g),twist_ae q p g,Lp.coeFn_smul c g,Lp.coeFn_smul c (twist q p g)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]; rw [h1,h4,Pi.smul_apply,h2]; simp [twistFunc,h3,mul_left_comm]
  norm_map' g := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [twist_ae q p g] with x hx
    simp [hx,twistFunc,packetPhase_unit]
def phaseReflect {d:ℕ} (q p:Xspace d) : PhysicalH d→ₗᵢ[ℂ]PhysicalH d :=
  (twistIso q p).comp (Lp.compMeasurePreservingₗᵢ ℂ (reflectAt q) (reflect_preserving q))
theorem phaseReflect_ae {d:ℕ} (q p:Xspace d) (g:PhysicalH d) :
    phaseReflect q p g =ᵐ[volume] (fun x=>conj (packetPhase q p x)*g (reflectAt q x)) := by
  let G := Lp.compMeasurePreserving (reflectAt q) (reflect_preserving q) g
  change twist q p G =ᵐ[volume] _
  filter_upwards [twist_ae q p G,Lp.coeFn_compMeasurePreserving g (reflect_preserving q)] with x hx hy
  change G x = g (reflectAt q x) at hy
  simp [hx,twistFunc,hy]
#print axioms phaseReflect_ae
end
end Flandrin
