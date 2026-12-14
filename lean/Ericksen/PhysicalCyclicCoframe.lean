import Ericksen.PrincipalLeafPressures
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- For a positively oriented orthonormal column frame, the cyclic area
of two arbitrary vectors equals the alternating product of the other
two director readings. -/
theorem principal_leaf_area {U : Mat} (ort : U.transpose*U=1) (det : U.det=1) (i : Fin 3) (A B : V) :
    let e:=fun k : Fin 3=>fun j : Fin 3=>U j k
    let j:=Spectrum.nextIndex i
    let k:=Spectrum.lastIndex i
    dot (crossProduct A B) (e i)=dot (e j) A*dot (e k) B-dot (e j) B*dot (e k) A := by
  intro e j k
  have frame : gram e (fun _=>1) := by
    intro t s
    simpa only [mul_apply,transpose_apply,one_apply] using congrArg (fun M : Mat=>M t s) ort
  have vol : signedRulerVolume e=1 := by
    rw [←det,Matrix.det_fin_three];simp [signedRulerVolume,e,dotProduct,cross_apply,Fin.sum_univ_three];ring
  obtain ⟨a,b,c⟩:=unit_ruler_cross_axes e frame
  simp only [vol,one_smul] at a b c
  have cross : crossProduct (e j) (e k)=e i := by fin_cases i;exact a;exact b;exact c
  change dotProduct (crossProduct A B) (e i)=_
  rw [←cross,cross_dot_cross]
  change dotProduct A (e j)*dotProduct B (e k)-dotProduct A (e k)*dotProduct B (e j)=_
  simp only [dotProduct_comm A,dotProduct_comm B];unfold dot dotProduct;ring

/-- Positive coframe determinant at the mark. Each scaled row of the
coframe is one row of the transposed signed eigenbasis times exp(pᵢ). -/
theorem pressure_leaf_orientation (A : V → Mat) (p : Fin 3 → V → ℝ) (z : V)
    (orient : (A z).det=1) :
    0<(Matrix.of (fun i j=>pressureLeafForm (principalColumn A i) (p i) z (basisVector j)) : Mat).det := by
  have eq : Matrix.of (fun i j=>pressureLeafForm (principalColumn A i) (p i) z (basisVector j))=
      diagonal (fun i=>Real.exp (p i z))*(A z).transpose := by
    ext i j;simp [pressureLeafForm,axisForm_apply,dot,basisVector,diagonal_mul,principalColumn_apply]
  rw [eq,det_mul,det_transpose,orient,mul_one,det_diagonal]
  exact Finset.prod_pos fun i _=>Real.exp_pos _

/-- The coefficient of the complementary area form is exp(2pᵢ) times
the helicity of the unscaled unit director. This includes the orientation
and uses the zero-sum pressure normalization. -/
theorem principal_leaf_exterior {A : V → Mat} {p : Fin 3 → V → ℝ} {x : V} (i : Fin 3)
    (ort : ∀ᶠ y in 𝓝 x,(A y).transpose*A y=1) (pos : (A x).det=1) (sum : p 0 x+p 1 x+p 2 x=0)
    (de : DifferentiableAt ℝ (principalColumn A i) x)
    (bal : pressureBalances (Tilt.tensor (principalColumn A i) (principalColumn A i)) (p i) x) (S T : V) :
    let a:=fun j=>pressureLeafForm (principalColumn A j) (p j)
    let j:=Spectrum.nextIndex i
    let k:=Spectrum.lastIndex i
    leafExterior (a i) x S T=Real.exp (2*p i x)*directorHelicity (principalColumn A i) x*
      (a j x S*a k x T-a j x T*a k x S) := by
  intro a j k
  have unit : (fun y=>dot (principalColumn A i y) (principalColumn A i y)) =ᶠ[𝓝 x] fun _=>1 := by
    filter_upwards [ort] with y h
    simpa only [dot,principalColumn_apply,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] using congrArg (fun M : Mat=>M i i) h
  have area:=principal_leaf_area ort.self_of_nhds pos i S T
  have col (l : Fin 3) : (fun j=>A x j l)=principalColumn A l x := funext fun q=>(principalColumn_apply A l q x).symm
  change dot (crossProduct S T) (fun l=>A x l i)=_ at area
  simp only [col] at area
  have read (l : Fin 3) (v : V) : a l x v=Real.exp (p l x)*dot (principalColumn A l x) v := by
    unfold a pressureLeafForm;rw [axisForm_apply];exact smul_dotProduct ..
  have ss : 2*p i x+p j x+p k x=p i x := by fin_cases i <;> dsimp [j,k,Spectrum.nextIndex,Spectrum.lastIndex] <;> linarith only [sum]
  have ex : Real.exp (2*p i x)*Real.exp (p j x)*Real.exp (p k x)=Real.exp (p i x) := by rw [←Real.exp_add,←Real.exp_add,ss]
  rw [pressure_leaf_exterior de unit bal,area]
  simp only [read]
  linear_combination -(directorHelicity (principalColumn A i) x *
    (dot (principalColumn A j x) S*dot (principalColumn A k x) T-dot (principalColumn A j x) T*dot (principalColumn A k x) S))*ex

/-- The pressure-scaled physical coframe satisfies the full cyclic system
where the selected unit director has zero helicity. The two surviving
coefficients are computed from the other physical helicities. -/
theorem physical_leaf_cyclic {d : V} (f : BasedFrame d) {p : Fin 3 → V → ℝ}
    (sum : ∀ y,p 0 y+p 1 y+p 2 y=0)
    (bal : ∀ i,pressureBalances (Tilt.tensor (principalColumn f.axes i) (principalColumn f.axes i)) (p i) f.point)
    (normal : ∀ᶠ y in 𝓝 f.point,directorHelicity (principalColumn f.axes 0) y=0) :
    let a:=fun i=>pressureLeafForm (principalColumn f.axes i) (p i)
    let k:=fun i y=>Real.exp (2*p i y)*directorHelicity (principalColumn f.axes i) y
    ∀ᶠ y in 𝓝 f.point,leafCyclic a (k 1) (k 2) y := by
  intro a k
  have nearBal:=eventually_all.mpr (fun i=>eventually_eventually_nhds.mpr (bal i))
  filter_upwards [f.frame,eventually_eventually_nhds.mpr f.frame,normal,nearBal] with y h loc zero hb
  have de (i) : DifferentiableAt ℝ (principalColumn f.axes i) y :=
    differentiableAt_pi.mpr fun j=>by simpa only [principalColumn_apply] using (h.2.2.2 j i).differentiableAt (by decide)
  intro S T
  have e (i) := principal_leaf_exterior i (loc.mono fun _ t=>t.2.1) h.1 (sum y) (de i) (hb i) S T
  exact ⟨by simpa only [zero,mul_zero,zero_mul] using e 0,e 1,e 2⟩
end
end Ericksen.OneTwist
