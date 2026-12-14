import Ericksen.ExactAngularMetricWork

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Antisymmetrizing the two pressure primitives in parallel great-circle
directions. The second derivatives of the three scalar potentials cancel by
Schwarz symmetry. The remaining wedge coefficient is 1/(4N). -/
theorem spherical_work_curl (p : V) (r K : ℝ) (E : Mat) (u s P Z : V → ℝ)
    (X : Fin 2 → ℝ) (Y : Mat → Fin 2 → ℝ)
    (sm : ContDiffAt ℝ 2 u (p+r • E 0) ∧ ContDiffAt ℝ 2 s (p+r • E 0) ∧
      ContDiffAt ℝ 2 P (p+r • E 0) ∧ ContDiffAt ℝ 2 Z (p+r • E 0))
    (nz : u (p+r • E 0)≠0)
    (forward : ∀ a : Fin 2,let x:=p+r • E 0
      X a=angularDifferential P p r E a-(K/(4*u x)-s x/(4*(u x)^2))*angularDifferential u p r E a-
        angularDifferential s p r E a/(8*u x))
    (work : ∀ i j : Fin 2,i≠j → ∀ᶠ t in 𝓝 (0:ℝ),
      let B:=circleRuler E i t
      let x:=coneCircle p r E i.succ t
      Y B j=angularDifferential Z p r B j+u x*angularDifferential P p r B j-
        (K/4+s x/(8*u x))*angularDifferential u p r B j) :
    let x:=p+r • E 0
    let du:=angularDifferential u p r E
    let ds:=angularDifferential s p r E
    deriv (fun t=>Y (circleRuler E 0 t) 1) 0-deriv (fun t=>Y (circleRuler E 1 t) 0) 0-
      (du 0*X 1-du 1*X 0)-(du 0*ds 1-du 1*ds 0)/(4*u x)=0 := by
  intro x du ds
  let v:=fun a : Fin 2=>r • E a.succ
  let der:=fun f a=>angularDifferential f p r E a
  let H:=fun (f : V → ℝ) (a b : Fin 2)=>fderiv ℝ (fderiv ℝ f) x (v a) (v b)
  have sphere_chain_local {f : V → ℝ} (sf : ContDiffAt ℝ 2 f x) (i : Fin 2) := sphere_scalar_derivative (p:=p) (r:=r) (E:=E) i (sf.differentiableAt (by norm_num))
  have sym {f : V → ℝ} (reg : ContDiffAt ℝ 2 f x) (a b) : H f a b=H f b a :=
    reg.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
  have at0 (i : Fin 2) : coneCircle p r E i.succ 0=x:=by simp [x,coneCircle]
  have zer (i : Fin 2) : circleRuler E i 0=E:=circle_ruler_zero .. 
  have hess {f : V → ℝ} (sf : ContDiffAt ℝ 2 f x) {i j : Fin 2} (ne : i≠j) :
      HasDerivAt (fun t=>angularDifferential f p r (circleRuler E i t) j) (H f i j) 0 := by
    have dj := (sf.fderiv_right (m:=1) (by norm_num)).differentiableAt le_rfl
    have ev:=dj.hasFDerivAt.clm_apply (hasFDerivAt_const (v j) x)
    have a:=(at0 i ▸ ev).comp_hasDerivAt 0 (cone_circle_velocity p r E i.succ)
    have row (t) : circleRuler E i t j.succ=E j.succ := by change circleParallel E i.succ j.succ t=_;simp [circleParallel,ne]
    simp only [angularDifferential,row]
    simpa [Function.comp_def,H,v,at0] using a
  let coeff:=fun z=>K/4+s z/(8*u z)
  have c' (i) : HasDerivAt (coeff ∘ coneCircle p r E i.succ)
      (ds i/(8*u x)-s x*du i/(8*(u x)^2)) 0 := by
    have hu:=sphere_chain_local sm.1 i
    have hs:=sphere_chain_local sm.2.1 i
    have z : 8*(u ∘ coneCircle p r E i.succ) 0≠0 := by rw [Function.comp_apply,at0];exact mul_ne_zero (by norm_num) nz
    have h:=(hs.div (hu.const_mul 8) z).const_add (K/4)
    convert h using 1
    simp only [Function.comp_apply,at0];dsimp only [du,ds];field_simp [nz];ring
  have cross (i j : Fin 2) (ne : i≠j) :
      deriv (fun t=>Y (circleRuler E i t) j) 0=
        H Z i j+du i*der P j+u x*H P i j-
        ((ds i/(8*u x)-s x*du i/(8*(u x)^2))*du j+coeff x*H u i j) := by
    have h:=((hess sm.2.2.2 ne).add ((sphere_chain_local sm.1 i).mul (hess sm.2.2.1 ne))).sub ((c' i).mul (hess sm.1 ne))
    have e : (fun t=>Y (circleRuler E i t) j) =ᶠ[𝓝 0] _ := work i j ne
    exact e.deriv_eq.trans (h.deriv.trans (by simp [Function.comp_apply,at0,zer,der,du,coeff,add_assoc]))
  rw [cross 0 1 (by decide),cross 1 0 (by decide),sym sm.1 1 0,sym sm.2.2.1 1 0,sym sm.2.2.2 1 0,
    forward 0,forward 1]
  change _-(du 0*(der P 1-(_/(4*u x)-s x/(4*(u x)^2))*du 1-ds 1/(8*u x))-
    du 1*(der P 0-(K/(4*u x)-s x/(4*(u x)^2))*du 0-ds 0/(8*u x)))-_=0
  field_simp [nz];ring
end
end Ericksen.Plane.Dilation
