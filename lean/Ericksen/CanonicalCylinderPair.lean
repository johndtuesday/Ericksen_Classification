import Ericksen.OrbitArea
import Ericksen.OrbitReadings
import Ericksen.OrbitForce

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame Compatibility Tilt
open scoped ContDiff

/-- Contract the actual pullback with the two measured velocity vectors. -/
theorem gram_reading (c : Chart) {x : V} (hx : x∈c.source) (u w : V) :
    pulledMetric c ⟨x⟩ u w=dot ((pullMetric (placed c) x).mulVec u) w := by
  have df : DifferentiableAt ℝ (placed c) x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).differentiableAt (by simp)
  let J := jac (placed c) x
  change dotProduct (J.mulVec u) (J.mulVec w)=dotProduct ((pullMetric (placed c) x).mulVec u) w
  rw [dotProduct_mulVec,← mulVec_transpose,pullMetric,chartJac_eq df,← mulVec_mulVec]

/-- In the canonical source rotation coordinates, the marked axis is principal
under the original equilibrium predicate and a fixed material spectrum.
Both the orbit block and the two constant radial force equations are derived. -/
theorem canonical_cylinder_principal (c : Chart) (inc : incompressible c) (L S : ℝ)
    (spec : fixedReadings c L S)
    (g h : Generator 0) (z o : ℝ) (ho : 0<o) (mark : c.base.coords=ray z o)
    (rot : g.spin=basisVector 2) (center : g.translation=0) (v : V) (nv : v≠0)
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x)) :
    principalSource c c.base.coords (basisVector 2) := by
  let f := placed c; let H := fun r => pullMetric f (ray z r)
  let U := fun r => H r 1 0; let W := fun r => H r 2 0
  let k := dot v v
  have lin (x : V) : g.field x=crossProduct (basisVector 2) x := by simp [Generator.field,g.rotation_eq_cross,rot,center]
  have vel (r : ℝ) : g.field (ray z r)=r • basisVector 1 := by
    rw [lin]; funext i; fin_cases i <;> simp [crossProduct,basisVector,ray]
  have b1 : g.rotation (basisVector 1)=(-1:ℝ) • basisVector 0 := by
    rw [g.rotation_eq_cross,rot]; funext i; fin_cases i <;> simp [crossProduct,basisVector]
  have b2 : g.rotation (basisVector 2)=0 := by rw [g.rotation_eq_cross,rot,cross_self]
  have sf : ContDiffAt ℝ 2 f c.base.coords :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds c.hasBase)).of_le (by decide)
  have dg (a : Generator 0) (x : V) : HasFDerivAt a.field a.rotation x := by
    simpa [Generator.field] using a.rotation.hasFDerivAt.add_const a.translation
  have th := pushforward_axial_derivative f g.field h.field sf (dg _ _).differentiableAt (dg _ _).differentiableAt
    (pair.mono fun _ e => e.symm) ax (by rw [(dg _ _).fderiv]; exact b2)
  rw [(dg _ _).fderiv] at th
  have aligned : g.spin=g.spin 2 • basisVector 2 := by simp [rot,basisVector]
  obtain ⟨s,a,m,_,block⟩ := orbit_gram_affine c inc.1 g h v nv aligned th ax pair
  have area (r : ℝ) : orbitArea g (ray z r)=r^2/2 := by simp [orbitArea,rot,center,ray,basisVector]; ring
  have push : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ f x (basisVector 2)=(constantTranslation v).field (f x) := by
    simpa only [constantTranslation_field] using ax
  obtain ⟨P,Q,force⟩ := ray_force_equations c inc g h (constantTranslation v) z o 1 id mark vel b1 b2 push pair
  have path : Tendsto (ray z) (𝓝 o) (𝓝 c.base.coords) := mark ▸ (ray_derivative z o).continuousAt.tendsto
  have spectral : ∀ᶠ r in 𝓝 o,tr (H r)=L ∧ squaredReading (H r)=S := path.eventually spec
  have shape : ∀ᶠ r in 𝓝 o,let A := (a+s*r^2)/r^2; let M := (m+0*r^2)/r; let D := k+0*r^2
      H r=symTensor (L-A-D) (U r) (W r) A M D := by
    filter_upwards [path.eventually block,path.eventually (c.openSource.mem_nhds c.hasBase),
      spectral,isOpen_ne.mem_nhds ho.ne'] with r bl hx read nr
    have e := bl; rw [vel,area] at e
    simp only [gram_reading c hx,mulVec_smul,smul_dotProduct,dotProduct_smul] at e
    have coord (i j : Fin 3) : dot ((H r).mulVec (basisVector i)) (basisVector j)=H r j i := by
      simp [dot,basisVector,mulVec,dotProduct]
    have sm (t : ℝ) (u w : V) : dot (t • u) w=t*dot u w := smul_dotProduct _ _ _
    have ms (t : ℝ) (u w : V) : dot u (t • w)=t*dot u w := dotProduct_smul _ _ _
    change dot (r • (H r).mulVec (basisVector 1)) (r • basisVector 1)=_ ∧
      dot (r • (H r).mulVec (basisVector 1)) (basisVector 2)=_ ∧ dot ((H r).mulVec (basisVector 2)) (basisVector 2)=_ at e
    rw [sm,ms,sm,coord,coord,coord] at e
    have A : H r 1 1=(a+s*r^2)/r^2 := by apply (eq_div_iff (pow_ne_zero _ nr)).2; nlinarith only [e.1]
    have M : H r 2 1=m/r := by apply (eq_div_iff nr).2; linarith only [e.2.1]
    have D : H r 2 2=k := e.2.2
    have trace : H r 0 0+H r 1 1+H r 2 2=L := by simpa only [tr,Fin.sum_univ_three] using read.1
    have T : H r 0 0=L-(a+s*r^2)/r^2-k := by linarith
    have sym (i j : Fin 3) : H r i j=H r j i := pullMetric_symmetric f _ i j
    ext i j; fin_cases i <;> fin_cases j <;> simp [symTensor,U,W,T,A,D,M,sym 0 1,sym 0 2,sym 1 2]
  have ode : ∀ᶠ r in 𝓝 o,DifferentiableAt ℝ U r ∧ DifferentiableAt ℝ W r ∧
      r*deriv U r+2*U r=P ∧ deriv W r+W r/r=Q := by
    filter_upwards [force,isOpen_ne.mem_nhds ho.ne'] with r h nr
    refine ⟨h.1,h.2.1,by simpa only [id_eq,mul_one,one_mul] using h.2.2.1,?_⟩
    have e : r*deriv W r+W r=r*Q := by simpa only [id_eq,one_mul] using h.2.2.2
    field_simp [nr]; linarith
  apply principal_of_cylindrical_orbit c c.hasBase H 1 U W o L S P Q a s m 0 k 0 ho
    (by simp) (by simp) _ shape ode (spectral.mono fun _ h => h.2)
  simp [BlockStress.conjugate,H,f,← mark]

end
end Ericksen.OrbitPair
