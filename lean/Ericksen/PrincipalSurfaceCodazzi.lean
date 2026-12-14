import Ericksen.PrincipalSurfaceCoordinates

namespace Ericksen.Variable
open Set Filter Topology Ericksen.Plane Ericksen.Local Ericksen.Frame
noncomputable section

open Ericksen.Local.Cartesian Ericksen.Phase Matrix
variable {U : Set P} {X : P→V} {e : Fin 3→P→V} {h : Fin 2→P→ℝ} {k : Fin 2→ℝ}

/-- Differentiation of the actual orthonormal frame gives the skew relation for
all its Cartesian first derivatives, in either parameter direction. -/
theorem principal_net_frame_skew (a : ConstantPrincipalNet U X e h k) (op : IsOpen U) {z : P} (hz : z∈U)
    (i : Fin 2) (j l : Fin 3) :
    dot (surfacePartial i (e j) z) (e l z) + dot (e j z) (surfacePartial i (e l) z)=0 := by
  have eq : (fun t=>dot (e j t) (e l t)) =ᶠ[𝓝 z] fun _=>if j=l then (1:ℝ) else 0:=
    Filter.mem_of_superset (op.mem_nhds hz) fun t ht=>a.unit t ht j l
  rw [←surface_partial_dot ((a.frame j z hz).differentiableAt (by decide)) ((a.frame l z hz).differentiableAt (by decide))]
  unfold surfacePartial;rw [eq.fderiv_eq,fderiv_const];rfl

/-- With distinct constant principal curvatures, commutation of the two mixed
derivatives of position and of normal forces the mixed position derivative to
vanish in curvature-line coordinates at arbitrary positive coordinate speeds. -/
theorem principal_net_mixed_zero (a : ConstantPrincipalNet U X e h k) (op : IsOpen U) {z : P} (hz : z∈U)
    {i j : Fin 2} (diff : k i≠k j) : surfacePartial i (surfacePartial j X) z=0 := by
  have read (s t : Fin 2) : surfacePartial s (surfacePartial t (e 2)) z=
      (-k t) • surfacePartial s (surfacePartial t X) z := by
    have law : surfacePartial t (e 2) =ᶠ[𝓝 z] fun x=>(-k t) • surfacePartial t X x:=
      Filter.mem_of_superset (op.mem_nhds hz) (a.shape t)
    have reg : DifferentiableAt ℝ (surfacePartial t X) z:=
      (((a.position z hz).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt (by decide)
    change fderiv ℝ (surfacePartial t (e 2)) z (basisVector s)=(-k t) • fderiv ℝ (surfacePartial t X) z (basisVector s)
    rw [law.fderiv_eq,(reg.hasFDerivAt.const_smul (-k t)).fderiv];rfl
  have eq:=surface_partial_commute (a.frame 2 z hz) i j
  rw [read,read,←surface_partial_commute (a.position z hz) i j] at eq
  have vanish : (k i-k j) • surfacePartial i (surfacePartial j X) z=0:=by
    rw [show k i-k j=(-k j)-(-k i) by ring,sub_smul,eq,sub_self]
  exact (smul_eq_zero.mp vanish).resolve_left (sub_ne_zero.mpr diff)

/-- The two cross derivatives vanish separately for the unit tangent field and
its coordinate speed. This is the Codazzi separation before any normalization
to unit-speed parameters. -/
theorem principal_net_cross_rates (a : ConstantPrincipalNet U X e h k) (op : IsOpen U) {z : P} (hz : z∈U)
    {i j : Fin 2} (diff : k i≠k j) :
    surfacePartial i (h j) z=0 ∧ surfacePartial i (e j.castSucc) z=0 := by
  have zero:=principal_net_mixed_zero a op hz diff
  have law : surfacePartial j X =ᶠ[𝓝 z] fun x=>h j x • e j.castSucc x:=
    Filter.mem_of_superset (op.mem_nhds hz) (a.tangent j)
  have g : surfacePartial i (surfacePartial j X) z=surfacePartial i (fun x=>h j x • e j.castSucc x) z:=
    DFunLike.congr_fun law.fderiv_eq _
  rw [g,surface_partial_smul (a.speed j z hz).1 ((a.frame _ z hz).differentiableAt (by decide))] at zero
  have ort:=principal_net_frame_skew a op hz i j.castSucc j.castSucc
  have sym (v w : V) : dot v w=dot w v:=dotProduct_comm v w
  rw [←sym (surfacePartial i (e j.castSucc) z) _] at ort
  have orth : dot (surfacePartial i (e j.castSucc) z) (e j.castSucc z)=0:=by linarith
  have unit : dotProduct (e j.castSucc z) (e j.castSucc z)=1:=by simpa using a.unit z hz j.castSucc j.castSucc
  have val:=congrArg (fun w : V=>dotProduct w (e j.castSucc z)) zero
  change dotProduct (_+_) _=dotProduct 0 _ at val
  change dotProduct _ _=0 at orth
  simp only [add_dotProduct,smul_dotProduct,unit,orth,smul_eq_mul,mul_one,mul_zero,add_zero,zero_dotProduct] at val
  rw [val,zero_smul,zero_add] at zero
  exact ⟨val,(smul_eq_zero.mp zero).resolve_left (a.speed j z hz).2.ne'⟩

end
end Ericksen.Variable
