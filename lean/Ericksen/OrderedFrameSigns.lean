import Ericksen.ExteriorAxisReduction

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix

/-- The diagonal matrix for three independent column signs. -/
def signMatrix (s : Fin 3 → Bool) : Mat:=diagonal fun i=>if s i then (-1:ℝ) else 1

/-- The determinant-one sign choices for an ordered oriented principal frame. -/
abbrev FrameSign:={s : Fin 3 → Bool // (signMatrix s).det=1}

instance frameSignNonempty : Nonempty FrameSign:=⟨⟨fun _=>false,by simp [signMatrix]⟩⟩

/-- There are exactly four allowed sign triples. The first two bits
determine the third by the determinant constraint. -/
theorem frameSign_card : Nat.card FrameSign=4 := by
  let E : FrameSign ≃ Bool × Bool := {
    toFun := fun σ=>(σ.val 0,σ.val 1)
    invFun := fun p=>⟨![p.1,p.2,xor p.1 p.2],by
      rcases p with ⟨a,b⟩; cases a <;> cases b <;> norm_num [signMatrix,det_diagonal,Fin.prod_univ_three] <;> rfl⟩
    left_inv := by
      intro σ
      apply Subtype.ext; funext i
      have det:=σ.property
      fin_cases i
      · rfl
      · rfl
      · change xor (σ.val 0) (σ.val 1)=σ.val 2
        cases a : σ.val 0 <;> cases b : σ.val 1 <;> cases c : σ.val 2 <;>
          norm_num [signMatrix,det_diagonal,Fin.prod_univ_three,a,b,c] at det ⊢
    right_inv := fun _=>rfl }
  rw [Nat.card_congr E,Nat.card_eq_fintype_card]; decide

/-- An oriented orthogonal diagonalizer of the specified ordered spectrum. -/
def OrientedReading (d : V) (B A : Mat) : Prop:=
  A.det=1 ∧ A.transpose*A=1 ∧ B=BlockStress.conjugate A (diagonal d)

theorem signMatrix_square (s : Fin 3 → Bool) : signMatrix s*signMatrix s=1 := by
  rw [signMatrix,diagonal_mul_diagonal]
  convert (diagonal_one : diagonal (fun _ : Fin 3=>(1:ℝ))=1) using 2
  funext i
  split <;> norm_num

theorem reorient_reading {d : V} {B A : Mat} (h : OrientedReading d B A) (s : FrameSign) :
    OrientedReading d B (A*signMatrix s.val) := by
  let D:=signMatrix s.val
  have dt : D.transpose=D:=diagonal_transpose _
  have commute : D*diagonal d=diagonal d*D:=by simp [D,signMatrix,diagonal_mul_diagonal,mul_comm]
  have sq : D*D=1:=signMatrix_square _
  change OrientedReading d B (A*D)
  refine ⟨by rw [det_mul,h.1,show D.det=1 from s.property,one_mul],?_,?_⟩
  · rw [transpose_mul,dt,Matrix.mul_assoc,←Matrix.mul_assoc A.transpose,h.2.1,one_mul,sq]
  · rw [h.2.2]
    simp only [BlockStress.conjugate,transpose_mul,dt,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (diagonal d),←commute,Matrix.mul_assoc D,←Matrix.mul_assoc D,sq,one_mul]

/-- Different proper sign triples give different orthogonal frames. -/
theorem sign_action_injective {A : Mat} (orth : A.transpose*A=1) :
    Function.Injective (fun s : FrameSign=>A*signMatrix s.val) := by
  intro s t eq
  have diagEq:=congrArg (fun B : Mat=>A.transpose*B) eq
  dsimp only at diagEq
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,orth,one_mul,one_mul] at diagEq
  apply Subtype.ext
  funext i
  have entry:=congrArg (fun B : Mat=>B i i) diagEq
  simp only [signMatrix,diagonal_apply_eq] at entry
  cases h : s.val i <;> cases k : t.val i <;> norm_num [h,k] at entry ⊢

/-- All oriented frames for a fixed simple spectrum are obtained by exactly
one determinant-one column-sign change from any one of them. -/
theorem oriented_frame_orbit {d : V} (inj : Function.Injective d) {B A : Mat}
    (a : OrientedReading d B A) (Q : Mat) :
    OrientedReading d B Q ↔ ∃ s : FrameSign,A*signMatrix s.val=Q := by
  constructor
  · intro b
    obtain ⟨unit,cols⟩:=spectral_column_signs inj a.2.1 b.2.1 (a.2.2.symm.trans b.2.2)
    let v (i : Fin 3):=(A.transpose*Q) i i
    let bits (i : Fin 3):=decide (v i = -1)
    have sign (i) : (if bits i then (-1:ℝ) else 1)=v i := by
      have u : v i*v i=1:=unit i
      by_cases neg : v i= -1
      · simp [bits,neg]
      · have one : v i=1:=by rcases mul_self_eq_one_iff.mp u with h|h <;> tauto
        norm_num [bits,one]
    have form : A*signMatrix bits=Q:=by
      ext k i
      simp only [signMatrix,mul_diagonal,sign]
      exact (cols k i).symm
    have det1:=congrArg Matrix.det form
    rw [det_mul,a.1,b.1,one_mul] at det1
    exact ⟨⟨bits,det1⟩,form⟩
  · rintro ⟨s,rfl⟩
    exact reorient_reading a s

/-- Resigning a based frame preserves its chart and incompressibility and gives
the signed axes on the original Cartesian neighborhood. -/
def resignFrame {d : V} (h : BasedFrame d) (s : FrameSign) : BasedFrame d where
  chart:=h.chart
  inc:=h.inc
  axes:=fun y=>h.axes y*signMatrix s.val
  frame:=by
    filter_upwards [h.frame] with y hy
    have read : OrientedReading d (spatialB h.chart y) (h.axes y):=⟨hy.1,hy.2.1,hy.2.2.1⟩
    have rotated:=reorient_reading read s
    refine ⟨rotated.1,rotated.2.1,rotated.2.2,?_⟩
    intro a i
    simp only [signMatrix,mul_diagonal]
    exact (hy.2.2.2 a i).mul contDiffAt_const

end
end Ericksen.Plane.ScrewExterior
