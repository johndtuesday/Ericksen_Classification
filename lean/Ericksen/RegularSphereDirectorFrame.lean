import Ericksen.AngularSphereIndexFormula

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility

/-- On a regular unit sphere the projector-force slope of a co-rotating
pressure-balanced director has the same value at every mark. -/
theorem regular_sphere_slope_constant (e : V → V) (Y : Generator 1)
    (an : ∀ x,dot x x=1 → AnalyticAt ℝ e x)
    (bal : ∀ x,dot x x=1 → ∃ p,pressureBalances (Tilt.tensor e e) p x)
    (move : ∀ x,dot x x=1 → Tilt.dir Y.field e =ᶠ[𝓝 x] fun y=>Y.rotation (e y))
    (b : V) (hb : dot b b=1) :
    ∀ x,dot x x=1 → dot (divergence (Tilt.tensor e e) x) (Y.field x)=
      dot (divergence (Tilt.tensor e e) b) (Y.field b) := by
  let k:=fun x=>dot (divergence (Tilt.tensor e e) x) (Y.field x)
  have loc (x : V) (hx : dot x x=1) : k =ᶠ[𝓝 x] fun _=>k x:=
    director_force_slope_constant Y (an x hx).contDiffAt (move x hx) (bal x hx)
  have reg (x : V) (hx : dot x x=1) : AnalyticAt ℝ (fun y=>k y-k b) x:=
    (analyticAt_const.congr (loc x hx).symm).sub analyticAt_const
  have van:=analytic_unit_sphere_identity (fun y=>k y-k b) reg hb
    ((loc b hb).mono (fun y h _=>sub_eq_zero.mpr h))
  exact fun x hx=>sub_eq_zero.mp (van x hx)

/-- At a mark in an orthonormal frame germ the three Cartesian projector
forces sum to zero. Differentiability at the mark suffices. -/
theorem orthogonal_director_forces_sum (e : Fin 3 → V → V) (x : V)
    (reg : ∀ i,DifferentiableAt ℝ (e i) x)
    (frame : ∀ᶠ y in 𝓝 x,let B : Mat:=fun i=>e i y; B.transpose*B=1) :
    ∑ i,divergence (Tilt.tensor (e i) (e i)) x=0 := by
  have entry (a b : Fin 3) : (fun y=>∑ i,e i y a*e i y b) =ᶠ[𝓝 x] fun _=>(1:Mat) a b:=
    frame.mono fun y h=>congrFun (congrFun h a) b
  have d (i a : Fin 3) : DifferentiableAt ℝ (fun y=>e i y a) x:=(differentiableAt_pi.mp (reg i)) a
  have jet (a b : Fin 3) : ∑ i,fderiv ℝ (fun y=>e i y a*e i y b) x (basisVector b)=0:=by
    have eq:=(entry a b).fderiv_eq (𝕜:=ℝ)
    rw [fderiv_sum (fun i _=>(d i a).mul (d i b)),fderiv_const] at eq
    simpa using congrArg (fun L : V →L[ℝ] ℝ=>L (basisVector b)) eq
  ext a
  simp only [Finset.sum_apply,Pi.zero_apply,divergence,Tilt.tensor]
  rw [Finset.sum_comm];simp [jet]

/-- In an analytic orthonormal frame on a regular unit sphere with
balanced co-rotating projectors, there is a fixed label whose slope is
nonpositive and whose helicity vanishes everywhere on the sphere.
Neither the label nor any sign of any slope is supplied as data. -/
theorem regular_sphere_frame_untwisted_label (e : Fin 3 → V → V) (Y : Generator 1) (center : Y.field 0=0)
    (an : ∀ i x,dot x x=1 → AnalyticAt ℝ (e i) x)
    (frame : ∀ x,dot x x=1 → ∀ᶠ y in 𝓝 x,let B : Mat:=fun i=>e i y; B.transpose*B=1)
    (bal : ∀ i x,dot x x=1 → ∃ p,pressureBalances (Tilt.tensor (e i) (e i)) p x)
    (move : ∀ i x,dot x x=1 → Tilt.dir Y.field (e i) =ᶠ[𝓝 x] fun y=>Y.rotation (e i y)) :
    ∃ i : Fin 3,∀ x,dot x x=1 →
      dot (divergence (Tilt.tensor (e i) (e i)) x) (Y.field x)≤0 ∧ directorHelicity (e i) x=0 := by
  let b : V:=![1,0,0]
  have hb : dot b b=1:=by simp [b,dot,Fin.sum_univ_three]
  let f:=fun i=>divergence (Tilt.tensor (e i) (e i)) b
  have sum : ∑ i,f i=0:=orthogonal_director_forces_sum e b (fun i=>(an i b hb).differentiableAt) (frame b hb)
  have work : ∑ i,dot (f i) (Y.field b)=0:=by
    change ∑ i,dotProduct (f i) (Y.field b)=0
    rw [Fin.sum_univ_three] at sum ⊢
    rw [←add_dotProduct,←add_dotProduct,sum,zero_dotProduct]
  have pick : ∃ i,dot (f i) (Y.field b)≤0:=by
    by_cases h0 : dot (f 0) (Y.field b)≤0
    · exact ⟨0,h0⟩
    by_cases h1 : dot (f 1) (Y.field b)≤0
    · exact ⟨1,h1⟩
    refine ⟨2,?_⟩
    rw [Fin.sum_univ_three] at work
    linarith
  obtain ⟨i,hi⟩:=pick
  have neg (x : V) (hx : dot x x=1) := (regular_sphere_slope_constant (e i) Y (an i) (bal i) (move i) b hb x hx).le.trans hi
  have one (x : V) (hx : dot x x=1) : (fun y=>dot (e i y) (e i y)) =ᶠ[𝓝 x] fun _=>1:=by
    filter_upwards [frame x hx] with y gram
    let B : Mat:=fun j=>e j y
    have rows : B*B.transpose=1:=mul_eq_one_comm.mp gram
    have eq:=congrFun (congrFun rows i) i
    simpa only [one_apply_eq] using eq
  have flat:=regular_sphere_helicity_zero (e i) Y center (an i) one (bal i) (move i) (fun x hx _=>neg x hx)
  exact ⟨i,fun x hx=>⟨neg x hx,flat x hx⟩⟩

end
end Ericksen.Plane.Dilation
