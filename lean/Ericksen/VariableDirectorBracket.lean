import Ericksen.ImmersedLeafCompatibility

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Repeated
noncomputable section

/-- The Cartesian vector of the three partial derivatives of the invariant. -/
def invariantGradient (u : V→ℝ) (x : V) : V:=fun i=>pd i u x

/-- The Euclidean product rule for the actual derivative of a cross product. -/
theorem cross_reading_derivative {g m : V→V} {x : V} (dg : DifferentiableAt ℝ g x)
    (dm : DifferentiableAt ℝ m x) (v : V) :
    fderiv ℝ (fun y=>crossProduct (g y) (m y)) x v=
      crossProduct (fderiv ℝ g x v) (m x)+crossProduct (g x) (fderiv ℝ m x v) := by
  let mk (a b c d : Fin 3) (y : V):=g y a*m y b-g y c*m y d
  have jet (a b c d : Fin 3) := (((hasFDerivAt_pi'.mp dg.hasFDerivAt a).mul (hasFDerivAt_pi'.mp dm.hasFDerivAt b)).sub
    ((hasFDerivAt_pi'.mp dg.hasFDerivAt c).mul (hasFDerivAt_pi'.mp dm.hasFDerivAt d)))
  let L (a b c d : Fin 3):=fderiv ℝ (mk a b c d) x
  have hd : HasFDerivAt (fun y=>crossProduct (g y) (m y)) (ContinuousLinearMap.pi (![L 1 2 2 1,L 2 0 0 2,L 0 1 1 0] : Fin 3→V→L[ℝ]ℝ)) x:=by
    apply hasFDerivAt_pi.mpr;intro i;fin_cases i
    · exact (jet 1 2 2 1).differentiableAt.hasFDerivAt
    · exact (jet 2 0 0 2).differentiableAt.hasFDerivAt
    · exact (jet 0 1 1 0).differentiableAt.hasFDerivAt
  rw [hd.fderiv];ext i;fin_cases i <;>
    simp [cross_apply,L,mk,ContinuousLinearMap.pi_apply,(jet ..).fderiv] <;> ring

/-- Infinitesimal change of a Euclidean area vector under an arbitrary
matrix; evaluated without assuming the matrix is nonsingular. -/
theorem cross_matrix_transport (J : Mat) (a b : V) :
    J.mulVec (crossProduct a b)=J.trace • crossProduct a b-
      crossProduct (J.transpose.mulVec a) b-crossProduct a (J.transpose.mulVec b) := by
  ext i;fin_cases i <;> simp [cross_apply,Matrix.mulVec,dotProduct,Matrix.trace,Fin.sum_univ_three] <;> ring

/-- Lemma B.7: the actual tangent director commutes with gradient(u) × m.
The hypotheses are the unit and tangency identities on a germ, zero divergence,
and normal acceleration at the marked point. No adapted coordinates are assumed. -/
theorem physical_director_commutes {u : V→ℝ} {m : V→V} {x : V} {q : ℝ}
    (su : ContDiffAt ℝ 2 u x) (dm : DifferentiableAt ℝ m x)
    (measure : ∀ᶠ y in 𝓝 x,dot (m y) (m y)=1 ∧ dot (m y) (invariantGradient u y)=0)
    (div : (jac m x).trace=0) (acc : fderiv ℝ m x (m x)=q • invariantGradient u x) :
    let w:=fun y=>crossProduct (invariantGradient u y) (m y)
    fderiv ℝ w x (m x)=fderiv ℝ m x (w x) ∧ crossProduct (m x) (w x)=invariantGradient u x := by
  intro w
  let g:=invariantGradient u
  have dg : DifferentiableAt ℝ g x:=differentiableAt_pi.mpr fun i=>(normal_pd_regular (k:=1) su i).differentiableAt (by decide)
  have gp (i j : Fin 3) : jac g x i j=pd j (pd i u) x:=by
    exact (DFunLike.congr_fun ((hasFDerivAt_pi'.mp dg.hasFDerivAt i).fderiv) (basisVector j)).symm
  have sym : (jac g x).transpose=jac g x:=by ext i j;change jac g x j i=_;rw [gp,gp,normal_pd_commute su i j]
  have read (f : V→V) (v : V) (i : Fin 3) : (jac f x).transpose.mulVec v i=dot (pd i f x) v:=rfl
  have swap (a b : V) : dot a b=dot b a:=by simp only [dot,mul_comm]
  have unit : (jac m x).transpose.mulVec (m x)=0:=by
    ext i;rw [read]
    have e:=pd_congr (g:=fun _=>(1:ℝ)) (measure.mono fun _ h=>h.1) i
    rw [normal_pd_dot dm dm,swap (m x),show pd i (fun _ : V=>(1:ℝ)) x=0 from by simp [pd]] at e
    change _=0;linarith
  have tangent : fderiv ℝ g x (m x)= -((jac m x).transpose.mulVec (g x)):=by
    rw [←mat_action,←sym];ext i;rw [read,Pi.neg_apply,read]
    have e:=pd_congr (g:=fun _=>(0:ℝ)) (measure.mono fun _ h=>h.2) i
    change pd i (fun y=>dot (m y) (g y)) x=_ at e
    rw [normal_pd_dot dm dg,swap (m x),show pd i (fun _ : V=>(0:ℝ)) x=0 from by simp [pd]] at e
    linarith
  constructor
  · rw [cross_reading_derivative dg dm,acc,tangent,←mat_action,cross_matrix_transport,div,unit]
    change _=0 • crossProduct (g x) (m x)-_-crossProduct (g x) 0
    simp [g,cross_self]
  · change crossProduct (m x) (crossProduct (g x) (m x))=g x
    have e : crossProduct (m x) (crossProduct (g x) (m x))=
        dot (m x) (m x) • g x-dot (m x) (g x) • m x:=by
      ext i;fin_cases i <;> simp [cross_apply,dot,Fin.sum_univ_three] <;> ring
    rw [e,measure.self_of_nhds.1,show dot (m x) (g x)=0 from measure.self_of_nhds.2];simp

/-- Once the two flow columns are realized and the third coordinate is the
invariant itself, the Cartesian development has exactly unit determinant. -/
theorem adapted_unit_jacobian {X : V→V} {u : V→ℝ} {m : V→V} {z : V}
    (dx : DifferentiableAt ℝ X z) (du : DifferentiableAt ℝ u (X z))
    (label : ∀ᶠ y in 𝓝 z,u (X y)=y 2)
    (cols : pd 0 X z=m (X z) ∧ pd 1 X z=crossProduct (invariantGradient u (X z)) (m (X z)))
    (unit : dot (m (X z)) (m (X z))=1) (perp : dot (m (X z)) (invariantGradient u (X z))=0) :
    (jac X z).det=1 := by
  have L : u ∘ X =ᶠ[𝓝 z] fun y : V=>y 2:=label
  have at2:=DFunLike.congr_fun (L.fderiv_eq (𝕜:=ℝ)) (basisVector 2)
  rw [fderiv_comp z du dx] at at2
  have lhs : dot (invariantGradient u (X z)) (pd 2 X z)=1:=by
    have v:=pd 2 X z
    change fderiv ℝ u (X z) (pd 2 X z)=_ at at2
    have eval : fderiv ℝ (fun y : V=>y 2) z (basisVector 2)=1:=by
      change fderiv ℝ (ContinuousLinearMap.proj (2:Fin 3) : V→L[ℝ]ℝ) z (basisVector 2)=1
      simp [basisVector]
    rw [eval] at at2
    conv at at2 => lhs;arg 2;rw [←basis_sum (pd 2 X z)]
    simpa [dot,invariantGradient,pd,map_sum,map_smul,smul_eq_mul,mul_comm,basisVector,
      (ContinuousLinearMap.proj (2:Fin 3) : V→L[ℝ]ℝ).fderiv] using at2
  have cross : crossProduct (pd 0 X z) (pd 1 X z)=invariantGradient u (X z):=by
    rw [cols.1,cols.2]
    have id (a b : V) : crossProduct a (crossProduct b a)=dot a a • b-dot a b • a:=by
      ext i;fin_cases i <;> simp [cross_apply,dot,Fin.sum_univ_three] <;> ring
    rw [id,unit,perp];simp
  rw [←cross] at lhs
  simpa [jac,pd,Matrix.det_fin_three,cross_apply,dot,Fin.sum_univ_three] using (show (jac X z).det=dot (crossProduct (pd 0 X z) (pd 1 X z)) (pd 2 X z) by simp [jac,pd,Matrix.det_fin_three,cross_apply,dot,Fin.sum_univ_three];ring).trans lhs

end
end Ericksen.Variable
