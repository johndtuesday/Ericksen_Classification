import Ericksen.VectorShellJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Subtracting a constant from a Cartesian component preserves its Laplacian. -/
theorem component_laplacian_sub_const (f : V→ℝ) (b : ℝ) (x : V) :
    shearLaplacian (fun y=>f y-b) x=shearLaplacian f x := by
  have h (j) : partialD j (fun y=>f y-b)=partialD j f:=by funext y;simp only [partialD,fderiv_sub_const]
  simp only [shearLaplacian,h]

/-- The local regular-sphere vector Laplacian identity of I.4.2 follows from
C² regularity and the actual matching law near the specified nonpolar point. -/
theorem regular_sphere_vector_laplacian (F : V→V) (Y D : Generator 1) (q p : V) (U : Mat) (ω θ φ : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2)) (ns : Real.sin θ≠0)
    (reg : ContDiffAt ℝ 2 F (shellPoint q U 1 θ φ))
    (law : ∀ᶠ y in 𝓝 (shellPoint q U 1 θ φ),fderiv ℝ F y (Y.field y)=D.field (F y)) :
    let H:=vectorShellProfile F q p U;let A:=angularMismatch D ω
    ∀ j : Fin 3,shearLaplacian (fun y=>F y j) (shellPoint q U 1 θ φ)=
      (roundAngularLaplacian H θ φ+2 • H θ φ+A (A H) θ φ+3 • A H θ φ) j := by
  intro H A j
  let x:=shellPoint q U 1 θ φ
  let l:V →L[ℝ] ℝ:=ContinuousLinearMap.proj j
  let b:=l.comp D.rotation;let c:=b.comp D.rotation
  let Q:=fun (m : V →L[ℝ] ℝ)=>displacementReading m F p
  have smooth (m : V →L[ℝ] ℝ) : ContDiffAt ℝ 2 (Q m) x:=m.contDiff.contDiffAt.comp x (reg.sub contDiffAt_const)
  have row (m : V →L[ℝ] ℝ) : ∀ᶠ y in 𝓝 x,fderiv ℝ (Q m) y (Y.field y)=Q m y+Q (m.comp D.rotation) y:=by
    filter_upwards [law,reg.eventually (by norm_num)] with y eq sy
    exact measured_similarity_euler m F D Y p y cd (sy.differentiableAt (by decide)) eq
  have tr:=coupled_shell_laplacian (Q l) (Q b) (Q c) Y q U ω θ φ cy ort det spin ns (smooth l) (smooth b)
    (row l) (row b).self_of_nhds
  obtain ⟨rt,rp⟩:=vector_slice_regularity H θ φ (vector_profile_regular F q p U (θ,φ) reg)
  obtain ⟨t1,t2⟩:=measured_curve_jets l (fun u=>H u φ) θ rt
  obtain ⟨p1,p2⟩:=measured_curve_jets l (H θ) φ rp
  have b1:=(measured_curve_jets b (H θ) φ rp).1
  change shearLaplacian (fun y=>F y j-p j) x=deriv (deriv (fun s=>l (H s φ))) θ+
    Real.cos θ/Real.sin θ*deriv (fun s=>l (H s φ)) θ+((Real.sin θ)^2)⁻¹*deriv (deriv (fun t=>l (H θ t))) φ+
    2*l (H θ φ)+3*b (H θ φ)+c (H θ φ)-3*ω*deriv (fun t=>l (H θ t)) φ-2*ω*deriv (fun t=>b (H θ t)) φ+
    ω^2*deriv (deriv (fun t=>l (H θ t))) φ at tr
  rw [component_laplacian_sub_const,t1,t2,p1,p2,b1] at tr
  change _=l (_+2 • H θ φ+angularMismatch D ω (angularMismatch D ω H) θ φ+3 • angularMismatch D ω H θ φ)
  rw [angular_mismatch_square D ω H θ φ rp]
  simp only [show (2:ℕ)=1+1 by decide,show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul,roundAngularLaplacian,angularMismatch,map_add,map_nsmul,map_sub,map_smul,smul_eq_mul]
  change _=_ at tr
  dsimp only [b,c,ContinuousLinearMap.comp_apply] at tr
  linarith

/-- At a unit-radius mark the angular mismatch is exactly the failure
of the Cartesian derivative to match the two centered Euler fields. -/
theorem physical_euler_mismatch (F : V→V) (Y D : Generator 1) (q p : V) (U : Mat) (ω θ φ : ℝ)
    (cy : Y.field q=0) (cd : D.field p=0) (ort : U.transpose*U=1) (det : U.det=1)
    (spin : Y.spin=ω • U.mulVec (basisVector 2))
    (df : DifferentiableAt ℝ F (shellPoint q U 1 θ φ))
    (law : let x:=shellPoint q U 1 θ φ;fderiv ℝ F x (Y.field x)=D.field (F x)) :
    let x:=shellPoint q U 1 θ φ
    fderiv ℝ F x (x-q)-(F x-p)=angularMismatch D ω (vectorShellProfile F q p U) θ φ := by
  intro x
  let L:=(1:ℝ) • Cartesian.linear U
  let P:=L (Real.sin θ • polarDirections θ φ 2)
  have pt (t) : shellPoint q U 1 θ t=q+L (polarDirections θ t 0):=by simp [shellPoint,L,Cartesian.linear_apply]
  have path:=(L.hasFDerivAt.comp_hasDerivAt φ (polar_azimuth_jets θ φ).1).const_add q
  have pp : HasDerivAt (fun t=>shellPoint q U 1 θ t) P φ:=by simpa only [pt] using path
  have der:=((df.hasFDerivAt.comp_hasDerivAt φ pp).sub_const p).deriv
  have radius : x-q=L (polarDirections θ φ 0):=by dsimp [x];rw [pt];abel
  have rot : Y.rotation (x-q)=ω • P:=by rw [radius,shell_rotation_read Y U 1 ω ort det spin,(polar_spin_actions θ φ).1]
  change fderiv ℝ F x (Y.field x)=D.field (F x) at law
  rw [proper_centered_velocity Y q x cy,proper_centered_velocity D p _ cd,rot,map_add,map_smul] at law
  change _=D.rotation (F x-p)-ω • deriv (fun t=>F (shellPoint q U 1 θ t)-p) φ
  change deriv (fun t=>F (shellPoint q U 1 θ t)-p) φ=fderiv ℝ F x P at der
  rw [der]
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm,add_left_comm,add_assoc] using law)

end
end Ericksen.Plane.Dilation
