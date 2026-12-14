import Ericksen.PhysicalNullCurvature
import Ericksen.PhysicalNetCubic
namespace Ericksen.OneTwist
open Filter Topology Matrix Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- The unscaled first-order row and the compatibility cubic on the
middle-umbilical slice force a product of three particular bends to vanish. -/
theorem null_umbilical_cubic {B : Vec 6} {Z : V} (scalar : B 1+B 4=0)
    (cross : Z 1=0) (row : Z 0-B 1*(B 3+B 5)-B 3*B 4+2*B 4*B 5=0)
    (cubic : netCubic B Z=0) : B 0*B 1*B 5=0 := by
  have s : B 4= -B 1 := by linarith
  rw [s] at row
  have z : Z 0=3*B 1*B 5 := by linear_combination row
  unfold netCubic at cubic
  rw [scalar,cross,z,s] at cubic
  linear_combination cubic/3

/-- On an open middle-umbilical germ the physical Codazzi and normal
chart equations force a zero directed bend already at the marked point.
No sign restriction on the similarity velocity is required here. -/
theorem physical_umbilical_zero_bend {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (umb : netShapeRate L 1 0 =ᶠ[𝓝 F.base.coords] netShapeRate L 1 2) :
    let p:=F.base.coords
    netD L 2 (L 1) p=0 ∨ netD L 1 (L 2) p=0 ∨ netD L 0 (L 1) p=0 := by
  intro p
  let B:=netBends L p;let e:=netFrameField L
  let Z:=netAuxiliary e (fun k y=>netBends L y k) p
  have same : netShapeRate L 1 0 p=netShapeRate L 1 2 p := umb.self_of_nhds
  have co:=(physical_middle_codazzi_rates pos inj net).self_of_nhds
  change pd 2 (netShapeRate L 1 0) p=_ ∧ pd 0 (netShapeRate L 1 2) p=_ at co
  have ex : pd 0 (netShapeRate L 1 0) p=0 := by rw [pd_congr umb 0,co.2,same,sub_self,mul_zero]
  have ez : pd 2 (netShapeRate L 1 2) p=0 := by rw [←pd_congr umb 2,co.1,same,sub_self,mul_zero]
  rw [net_pd_from_frame L 0] at ex;rw [net_pd_from_frame L 2] at ez
  have dx := (mul_eq_zero.mp ex).resolve_left (Real.exp_ne_zero _)
  have dz := (mul_eq_zero.mp ez).resolve_left (Real.exp_ne_zero _)
  have zr : Z 1=0 := by
    change netD L 2 (fun y=> -netShapeRate L 1 2 y) p=0
    change fderiv ℝ (fun y=> -netShapeRate L 1 2 y) p (netFrameField L 2 p)=0
    rw [fderiv_neg,ContinuousLinearMap.neg_apply]
    exact neg_eq_zero.mpr dz
  have row:=(physical_net_first_order pos inj net).self_of_nhds 0 4
  change netD L 0 (netShapeRate L 1 0) p=Z 0-B 1*(B 3+B 5)-B 3*B 4+2*B 4*B 5 at row
  rw [dx] at row
  have sc : B 1+B 4=0 := by change -netShapeRate L 1 2 p+netShapeRate L 1 0 p=0;rw [same];ring
  have cub : netCubic B Z=0 := (physical_net_cubic pos inj net).self_of_nhds
  have z:=null_umbilical_cubic sc zr row.symm cub
  change netD L 2 (L 1) p*(-netD L 1 (L 2) p)*(-netD L 0 (L 1) p)=0 at z
  simpa [mul_eq_zero,or_assoc] using z

end
end Ericksen.OneTwist
