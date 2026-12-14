import Ericksen.RankAffineEntries

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- The radial strain column in the material frame, on a neighborhood of
any positive-radius, positive-speed point. -/
theorem rank_radial_column_germ (T : V → Mat) (p x : V)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x) :
    (fun y=>(T y).mulVec (coneUnit p y)) =ᶠ[𝓝 x]
      fun y=>coneReading T p y • coneUnit p y+
        (1/2 : ℝ) • (coneSpeed T p y • coneFrame T p y 1) := by
  have R:=cone_frame_regular T p x hr hv reg
  filter_upwards [((cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr)),
    (R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv))] with y ry vy
  have w:=(cone_frame_orthogonal T p y ry vy).2.2
  rw [←w,coneGradient]
  ext j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Differentiate the radial column in a unit-angular direction. The
moving radial vector contributes the whole ordinary strain column in
that tangent direction. -/
theorem rank_angular_column_rule (T : V → Mat) (p x : V)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x) (i : Fin 2) :
    let B:=coneFrame T p x;let X:=sphereField T p i
    let u:=coneReading T p;let v:=coneSpeed T p
    (fderiv ℝ T x (X x)).mulVec (B 0)+(T x).mulVec (B i.succ)=
      u x • B i.succ + along X u x • B 0 +
      (1/2 : ℝ) • (v x • ((if i=0 then -(B 0) else 0)+sphereConnection T p i x • B 2) + along X v x • B 1) := by
  intro B X u v
  let e:=coneUnit p
  let n:=fun y=>coneFrame T p y 1
  have R:=cone_frame_regular T p x hr hv reg
  have du:=R.1.differentiableAt (by decide)
  have dv:=R.2.2.1.differentiableAt (by decide)
  have de:=(cone_radial_regular p x hr).2.differentiableAt (by decide)
  have dn:=(R.2.2.2 1).differentiableAt (by decide)
  have prod:=rank_column_product T X e x (fun a b=>(reg a b).differentiableAt (by decide)) de
  have h:=(rank_radial_column_germ T p x hr hv reg).fderiv_eq (𝕜:=ℝ)
  have he : Tilt.dir X e x=B i.succ:=(sphere_radial_derivatives T p x hr hv i).2
  have hn:= (sphere_connection_rows T p x hr hv reg i).1
  rw [he] at prod
  refine prod.symm.trans ?_
  change fderiv ℝ _ x (X x)=_
  rw [h]
  change Tilt.dir X (fun y=>u y • e y + (1/2 : ℝ) • (v y • n y)) x=_
  rw [Tilt.dir_add X _ _ (du.smul de) ((dv.smul dn).const_smul _),Tilt.dir_smul X e u du de,he]
  have half : Tilt.dir X (fun y=>(1/2 : ℝ) • (v y • n y)) x =
      (1/2 : ℝ) • Tilt.dir X (fun y=>v y • n y) x := by
    exact DFunLike.congr_fun ((dv.smul dn).hasFDerivAt.const_smul (1/2 : ℝ)).fderiv _
  rw [half,Tilt.dir_smul X n v dv dn]
  change _+_+(_ : ℝ) • (v x • Tilt.dir (sphereField T p i) (fun y=>coneFrame T p y 1) x+_) = _
  rw [hn];rfl

end
end Ericksen.Plane.Dilation
