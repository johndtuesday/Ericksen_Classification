import Ericksen.SphereProjectorOrientation
import Ericksen.PhysicalTranslationTangent

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility
open private Ericksen.Frame.balance_congr from Ericksen.PhysicalTranslationTangent

/-- Co-rotation of the projector itself, tested on every fixed Cartesian
vector. This commutator law is independent of a choice of director sign. -/
def projectorCorotatesAt (Y : Generator 1) (P : V → Mat) (x : V) : Prop :=
  ∀ v : V,fderiv ℝ (fun y=>(P y).mulVec v) x (Y.field x)=
    Y.rotation ((P x).mulVec v)-(P x).mulVec (Y.rotation v)

/-- Differentiate the action of the actual dyadic projector on a fixed
Cartesian test vector along the physical generator. -/
theorem director_projector_derivative (e : V → V) (Y : Generator 1) (x v : V) (de : DifferentiableAt ℝ e x) :
    fderiv ℝ (fun y=>(Tilt.tensor e e y).mulVec v) x (Y.field x)=
      dot (Tilt.dir Y.field e x) v • e x + dot (e x) v • Tilt.dir Y.field e x := by
  let c:=fun y=>dot (e y) v
  have dc : DifferentiableAt ℝ c x:=DifferentiableAt.sum fun i _=>(differentiableAt_pi.mp de i).mul_const _
  have read : fderiv ℝ c x (Y.field x)=dot (Tilt.dir Y.field e x) v:=by
    simpa [along,Tilt.dir,c,dot] using Tilt.dot_derivative Y.field e (fun _=>v) de (differentiableAt_const _)
  simp_rw [line_projector_vector]
  have h:= (dc.hasFDerivAt.smul de.hasFDerivAt).fderiv
  change fderiv ℝ (fun y=>c y • e y) x _=_
  rw [h];simp [read,c,Tilt.dir,add_comm]

/-- At a differentiable unit director germ, co-rotation of the projector
is equivalent to co-rotation of its signed unit representative. -/
theorem projector_corotation_iff_director (Y : Generator 1) (P : V → Mat) (e : V → V) (x : V)
    (de : DifferentiableAt ℝ e x) (one : (fun y=>dot (e y) (e y)) =ᶠ[𝓝 x] fun _=>1)
    (eq : P =ᶠ[𝓝 x] Tilt.tensor e e) :
    projectorCorotatesAt Y P x ↔ Tilt.dir Y.field e x=Y.rotation (e x) := by
  let u:=e x
  let w:=Tilt.dir Y.field e x
  have hpair:=Tilt.dot_derivative Y.field e e de de
  have tangent : dot w u=0:=by
    change fderiv ℝ _ x _=dot w u+dot u w at hpair
    rw [one.fderiv_eq,fderiv_const,show dot u w=dot w u from dotProduct_comm ..] at hpair
    change 0=dot w u+dot w u at hpair
    linarith
  have ortho : dot u (Y.rotation u)=0:=by
    have h:=Y.skew u u;rw [show dot (Y.rotation u) u=dot u (Y.rotation u) from dotProduct_comm ..] at h;linarith
  have dp (v : V) : fderiv ℝ (fun y=>(P y).mulVec v) x (Y.field x)=dot w v • u+dot u v • w:=by
    have germ:=eq.fun_comp (fun M : Mat=>M.mulVec v)
    change (fun y=>(P y).mulVec v) =ᶠ[𝓝 x] fun y=>(Tilt.tensor e e y).mulVec v at germ
    rw [germ.fderiv_eq];exact director_projector_derivative e Y x v de
  have act (v : V) : (P x).mulVec v=dot u v • u:=eq.self_of_nhds ▸ line_projector_vector e x v
  constructor
  · intro h;have alongU:=h u
    simpa only [dp,act,tangent,ortho,show dot u u=1 from one.self_of_nhds,zero_smul,zero_add,one_smul,sub_zero] using alongU
  · intro h v
    rw [dp,act,act,show w=Y.rotation u from h,map_smul]
    have sk:=Y.skew u v
    have coeff : dot (Y.rotation u) v= -dot u (Y.rotation v):=by linarith
    rw [coeff,neg_smul];abel

/-- A common balancing pressure for the projector germ balances the
identical tensor germ of any local signed representative. -/
theorem representative_pressure_balance {P : V → Mat} {e : V → V} {x : V} {p : V → ℝ}
    (eq : P =ᶠ[𝓝 x] Tilt.tensor e e) (h : pressureBalances P p x) :
    pressureBalances (Tilt.tensor e e) p x := Ericksen.Frame.balance_congr eq.symm h

/-- Director helicity depends only on the ambient germ. In conjunction
with sign invariance this lets a conclusion pass to any local representative. -/
theorem director_helicity_germ {e f : V → V} {x : V} (eq : e =ᶠ[𝓝 x] f) : directorHelicity e x=directorHelicity f x := by
  have d (i j : Fin 3) : partialD i (fun y=>e y j) x=partialD i (fun y=>f y j) x:=by
    have h:=eq.fun_comp (fun v : V=>v j)
    exact DFunLike.congr_fun (h.fderiv_eq (𝕜:=ℝ)) _
  simp only [directorHelicity,eq.self_of_nhds,d]

end
end Ericksen.Plane.Dilation
