module
public import WignerN
public import PacketSpace
public import GramLift

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Set
open scoped ComplexConjugate ComplexInnerProductSpace BigOperators
noncomputable section
def turnParam {d:ℕ} (z:Fin d→ℂ) (i:Fin d) := I*z i
set_option maxHeartbeats 1400000 in
theorem turn_gram {d:ℕ} (z w:Fin d→ℂ) :
    ⟪packetLp (turnParam w),packetLp (turnParam z)⟫=⟪packetLp w,packetLp z⟫ := by
  rw [packetLp_gram,packetLp_gram]
  congr 1; apply Finset.prod_congr rfl; intro i _
  congr 1; simp only [turnParam,map_mul,Complex.conj_I]
  calc
    _ = -(I*I)*(2*z i*conj (w i)) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring
def turnOp (d:ℕ) : PhysicalH d→ₗᵢ[ℂ]PhysicalH d :=
  Classical.choose (coherent_gram_lift (@packetLp d) (fun z=>packetLp (turnParam z)) (packetLp_dense d) (fun w z=>turn_gram z w))
theorem turn_packet {d:ℕ} (z:Fin d→ℂ) : turnOp d (packetLp z)=packetLp (turnParam z) :=
  Classical.choose_spec (coherent_gram_lift (@packetLp d) (fun z=>packetLp (turnParam z)) (packetLp_dense d) (fun w z=>turn_gram z w)) z
theorem turn_four {d:ℕ} (f:PhysicalH d) :
    turnOp d (turnOp d (turnOp d (turnOp d f)))=f := by
  let T := (turnOp d).toContinuousLinearMap
  have hd : Dense (Submodule.span ℂ (range (@packetLp d)):Set (PhysicalH d)) := by
    rw [←Finsupp.range_linearCombination]; exact packetLp_dense d
  have he : T.comp (T.comp (T.comp T))=ContinuousLinearMap.id ℂ _ := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨z,rfl⟩
    change turnOp d (turnOp d (turnOp d (turnOp d (packetLp z))))=packetLp z
    repeat rw [turn_packet]
    congr 1; ext i; unfold turnParam
    simp only [←mul_assoc,Complex.I_mul_I,neg_one_mul,neg_mul,one_mul,neg_neg]
  exact DFunLike.congr_fun he f
def quarterTurn (d:ℕ) : PhysicalH d≃ₗᵢ[ℂ]PhysicalH d :=
  LinearIsometryEquiv.ofSurjective (turnOp d) (fun f=>⟨_,turn_four f⟩)
theorem quarterTurn_packet {d:ℕ} (z:Fin d→ℂ) : quarterTurn d (packetLp z)=packetLp (turnParam z) := turn_packet z
theorem turn_phasePlane (z w:ℂ) (q p:ℝ) :
    wigner1 (hermitePacket (I*z)) (hermitePacket (I*w)) q p =
    wigner1 (hermitePacket z) (hermitePacket w) p (-q) := by
  rw [wigner1_packets,wigner1_packets]
  congr 2; simp only [map_mul,Complex.conj_I,Complex.ofReal_neg]
  ring_nf; simp [Complex.I_sq]; ring
theorem turn_raw_packets {d:ℕ} (z w:Fin d→ℂ) (q p:Fin d→ℝ) :
    wignerN (packetVec (turnParam z)) (packetVec (turnParam w)) q p=
    wignerN (packetVec z) (packetVec w) p (-q) := by
  unfold packetVec
  rw [wignerN_product,wignerN_product]
  exact Finset.prod_congr rfl (fun i _=>turn_phasePlane (z i) (w i) (q i) (p i))
#print axioms quarterTurn_packet
#print axioms turn_raw_packets
end
end Flandrin
