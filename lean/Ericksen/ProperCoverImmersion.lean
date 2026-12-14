import Ericksen.CoverOrbitSection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- If the differential of the unit orbit foot kills a Cartesian vector,
that vector is exactly its log-radius derivative times the proper generator.
This holds also at points on the spin axis away from the center. -/
theorem orbit_foot_kernel_reading (Y : Generator 1) (q x : V) (center : Y.field q=0) (away : x≠q)
    (v : V) (zero : fderiv ℝ (unitOrbitFoot Y q) x v=0) :
    v=fderiv ℝ (centeredLogRadius q) x v • Y.field x := by
  let P:=unitOrbitFoot Y q
  let R:=centeredLogRadius q
  let T:=fun p : V × ℝ=>properRay Y q p.1 p.2
  let c:=R x
  let b:=P x
  have eq : (fun y=>T (P y,R y)) =ᶠ[𝓝 x] id :=
    (eventually_ne_nhds away).mono fun y h=>(unit_orbit_foot_data Y q y center h).2.2
  have start : T (b,c)=x := (unit_orbit_foot_data Y q x center away).2.2
  have dT : DifferentiableAt ℝ T (b,c):=(proper_ray_joint_smooth Y q).differentiable (by decide) _
  have dP := (unit_orbit_foot_smooth Y q x away).differentiableAt (by decide : (1 : WithTop ℕ∞)≤2)
  have dR := (centered_log_radius_jet q x away).1
  have d:=dT.hasFDerivAt.comp x (dP.hasFDerivAt.prodMk dR.hasFDerivAt)
  have recover:=DFunLike.congr_fun ((d.congr_of_eventuallyEq eq.symm).unique (hasFDerivAt_id x)) v
  have dt:=dT.hasFDerivAt.comp_hasDerivAt c ((hasDerivAt_const c b).prodMk (hasDerivAt_id c))
  have velocity : fderiv ℝ T (b,c) (0,1)=Y.field x :=
    dt.unique ((start ▸ (proper_ray_time Y q b center c).2) : HasDerivAt (properRay Y q b) (Y.field x) c)
  change fderiv ℝ T (b,c) (fderiv ℝ P x v,fderiv ℝ R x v)=v at recover
  change fderiv ℝ P x v=0 at zero
  rw [zero,show ((0:V),fderiv ℝ R x v)=fderiv ℝ R x v • ((0:V),(1:ℝ)) by simp, map_smul,velocity] at recover
  exact recover.symm

/-- The sphere quotient on the two-clock section is an immersion everywhere.
The proof uses transversality of the fixed section to the vertical clock,
bijectivity of the development differential, and the orbit-foot kernel. -/
theorem proper_cover_quotient_immersion {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (g : Generator (-1))
    (field : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (q : V)
    (center : (outwardGenerator g).field q=0) (away : ∀ z,G z≠q)
    (imm : ∀ z,Function.Injective (fderiv ℝ G z)) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (properCoverQuotient G g q) p) := by
  let S:=coverPlaneSlice
  let z:=S p
  let x:=G z
  let Y:=outwardGenerator g
  let P:=unitOrbitFoot Y q
  have dp:=(unit_orbit_foot_smooth Y q x (away _)).differentiableAt (by decide : (1 : WithTop ℕ∞)≤2)
  have dg:=(an z).differentiableAt
  have d:=dp.hasFDerivAt.comp p (dg.hasFDerivAt.comp p (S.hasFDerivAt (x:=p)))
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have zero : fderiv ℝ P x (fderiv ℝ G z (S v))=0 :=
    (DFunLike.congr_fun d.fderiv v).symm.trans hv
  let a:=fderiv ℝ (centeredLogRadius q) x (fderiv ℝ G z (S v))
  have k:=orbit_foot_kernel_reading Y q x center (away _) _ zero
  have eq : S v=(-a) • basisVector 2 := by
    apply imm z
    rw [map_smul,field]
    exact k.trans (by change a • (outwardGenerator g).field x=(-a) • g.field x;rw [outward_generator_field,smul_neg,neg_smul])
  exact Prod.ext (by simpa [S,coverPlaneSlice,basisVector] using congrFun eq (0:Fin 3))
    (by simpa [S,coverPlaneSlice,basisVector] using congrFun eq (1:Fin 3))
end
end Ericksen.OneTwist
