import Ericksen.SectionCircleReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm
open scoped unitInterval

/-- A spherical point of any radius can be placed at a prescribed colatitude
and zero longitude by changing the auxiliary Cartesian ruler. -/
theorem tilt_ruler_through_mark (q : V) (U : Mat) (ort : U.transpose*U=1) (r s t a : ℝ) :
    ∃ W : Mat,W.transpose*W=1 ∧ shellPoint q W r a 0=shellPoint q U r s t := by
  have frame (θ φ : ℝ) : (F4.axes θ φ).mulVec (basisVector 0)=polarDirections θ φ 0 := by
    ext j;fin_cases j <;> simp [F4.axes,F3.rotation,polarDirections,mulVec,dotProduct,mul_apply,basisVector,Fin.sum_univ_three] <;> ring
  let A:=F4.axes s t;let B:=F4.axes a 0;let W:=U*A*B.transpose
  have oa:=F4.axes_orth s t;have ob:=F4.axes_orth a 0
  refine ⟨W,?_,?_⟩
  · dsimp [W];simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc U.transpose U,ort,one_mul,←Matrix.mul_assoc A.transpose A,oa,one_mul,mul_eq_one_comm.mp ob]
  · unfold shellPoint
    rw [←frame,←frame];dsimp [W]
    rw [mulVec_mulVec,Matrix.mul_assoc (U*A),ob,mul_one,mulVec_mulVec]

/-- The auxiliary latitude is a Euclidean arclength circle through the
specified mark. Its reciprocal radius is the exact acceleration cap. -/
theorem latitude_material_loop (c : MaterialCircleBand) (U : Mat) (ort : U.transpose*U=1)
    {r a : ℝ} (hr : 0<r) (sa : 0<Real.sin a)
    (band : ∀ s,shellPoint c.sourceCenter U r a (s/(r*Real.sin a))-c.sourceCenter∈c.band)
    (cap : 1/(r*Real.sin a)≤c.accelerationBound) :
    ∃ L : MaterialLoop c,L.period=2*Real.pi*(r*Real.sin a) ∧
      ∀ s,L.point s=shellPoint c.sourceCenter U r a (s/(r*Real.sin a)) := by
  let Q:=U.transpose
  have oQ : Q.transpose*Q=1:=by simpa [Q] using mul_eq_one_comm.mp ort
  let P : MaterialRoundPlane :=
    { origin:=c.sourceCenter+(r*Real.cos a) • Q 2,u:=Q 0,v:=Q 1
      uu:=by simpa using sphere_row_dot oQ 0 0
      vv:=by simpa using sphere_row_dot oQ 1 1
      uv:=by simpa using sphere_row_dot oQ 0 1 }
  have eq (s : ℝ) : roundParam P (r*Real.sin a) s=shellPoint c.sourceCenter U r a (s/(r*Real.sin a)) := by
    ext j;simp [roundParam,meridianCircle,shellPoint,P,Q,polarDirections,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring
  have normal (i : Fin 3) (ne : (2:Fin 3)≠i) : dot (P.origin-c.sourceCenter) (Q i)=0 := by
    change dotProduct (c.sourceCenter+_ - c.sourceCenter) (Q i)=0
    rw [add_sub_cancel_left,smul_dotProduct,show dotProduct (Q 2) (Q i)=0 from (sphere_row_dot oQ 2 i).trans (if_neg ne),smul_zero]
  exact ⟨materialRoundLoop c P _ (mul_pos hr sa) (normal 0 (by decide)) (normal 1 (by decide))
    (fun s=>eq s ▸ band s) cap,rfl,eq⟩

/-- A full periodic development on an auxiliary latitude from one actual
rim germ, provided its entire filled-in spherical cap avoids the physical
rotation axis. No previous angular return is assumed. -/
theorem latitude_rim_development {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (U : Mat) (ort : U.transpose*U=1) {r a : ℝ} (hr : 0<r) (sa : 0<Real.sin a)
    (axis : ∀ (t : I) φ,c.material.rotation (shellPoint c.sourceCenter U r (t.val*a) φ-c.sourceCenter)≠0)
    (F : V → V) (seed : materialRealizedAt d c F (shellPoint c.sourceCenter U r a 0)) :
    let R:=r*Real.sin a;let γ:=fun s=>shellPoint c.sourceCenter U r a (s/R)
    ∃ A : C(ℝ,AmbientGerm (id : V → V)),Function.Periodic A (2*Real.pi*R) ∧
      A 0=sheet F (γ 0) ∧ ∀ s,(A s).base=γ s ∧ materialRealizedGerm d c (A s) := by
  intro R γ
  let E (t : I) (s : ℝ) : Mat:=fun i=>U.mulVec (polarDirections (t.val*a) (s/R) i)
  have inputs : Continuous fun w : I × ℝ=>(w.1.val*a,w.2/R) := by fun_prop
  have ce (i : Fin 3) : Continuous (fun w : I × ℝ=>E w.1 w.2 i) := (polar_rows_continuous_full U i).comp (f:=fun w : I × ℝ=>(w.1.val*a,w.2/R)) inputs
  let H : C(I × ℝ,V):=⟨fun w=>c.sourceCenter+r • E w.1 w.2 0,continuous_const.add ((ce 0).const_smul r)⟩
  have hR : R≠0:=(mul_pos hr sa).ne'
  have period (t : I) : Function.Periodic (fun s=>H (t,s)) (2*Real.pi*R) := by
    intro s
    have eq : polarDirections (t.val*a) ((s+2*Real.pi*R)/R) 0=polarDirections (t.val*a) (s/R) 0 := by
      ext j;fin_cases j <;> simp [polarDirections,add_div,mul_div_cancel_right₀ _ hR]
    exact congrArg (fun v=>c.sourceCenter+r • U.mulVec v) eq
  have hub (s : ℝ) : H (0,s)=H (0,0) := by
    change c.sourceCenter+r • U.mulVec (polarDirections _ _ 0)=c.sourceCenter+r • U.mulVec (polarDirections _ _ 0)
    have eq : polarDirections (0*a) (s/R) 0=polarDirections (0*a) (0/R) 0:=by ext j;fin_cases j <;> simp [polarDirections]
    exact congrArg (fun v=>c.sourceCenter+r • U.mulVec v) eq
  have rim (s : ℝ) : H (1,s)=γ s := by simp [H,E,γ,shellPoint]
  have slices (s : ℝ) (i : Fin 3) : Continuous (fun t=>E t s i) := by
    let embed : I → I × ℝ:=fun t=>(t,s)
    have cemb : Continuous embed:=continuous_id.prodMk continuous_const
    exact (ce i).comp (f:=embed) cemb
  have frames (t : I) (s : ℝ) : (E t s).transpose*E t s=1 :=
    polar_directions_orthogonal U ort (t.val*a) (s/R)
  have rad (t : I) (s : ℝ) : H (t,s)=c.sourceCenter+r • E t s 0:=rfl
  have off (t : I) (s : ℝ) : c.material.rotation (H (t,s)-c.sourceCenter)≠0:=axis t (s/R)
  have atZero : H (1,0)=shellPoint c.sourceCenter U r a 0:=by rw [rim];simp [γ]
  have start : materialRealizedAt d c F (H (1,0)):=atZero.symm ▸ seed
  obtain ⟨A,per,first,phys⟩:=material_disk_rim (d:=d) pos inj c hr H E slices frames rad off hub (2*Real.pi*R) period F start
  refine ⟨A,per,?_,?_⟩
  · rw [first,rim]
  · intro s;exact ⟨(phys s).1.trans (rim s),(phys s).2⟩

end
end Ericksen.Plane.Dilation
