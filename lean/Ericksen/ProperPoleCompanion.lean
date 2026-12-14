import Ericksen.NonnullPoleAxes
import Ericksen.PrincipalLeafTangency
import Ericksen.PrincipalPhysicalWork
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Analyticity of the actual physical proper field follows from its
componentwise affine representation on the physical germ. -/
theorem proper_field_analytic {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y) :
    AnalyticAt ℝ X F.base.coords := by
  apply analyticAt_pi_iff.mpr
  intro i
  have h : AnalyticAt ℝ (fun y : V=>X F.base.coords i+
      netAxisRate L X 1 i F.base.coords*(y i-F.base.coords i)) F.base.coords :=
    analyticAt_const.add (analyticAt_const.mul (((ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt _).sub analyticAt_const))
  exact h.congr ((physical_common_field_affine inj net law).mono fun y e=>(e i).symm)

/-- Under proper open tangency the two frame readings of the lapse
differential have weight zero. This uses the measured bend evolution. -/
theorem proper_lapse_form_invariant {d : V} {f : BasedFrame d} {F J : Chart}
    {L : Fin 3 → V → ℝ} {X : V → V} {n : Fin 3} (inj : Function.Injective d)
    (net : physicalPrincipalNet f F J L)
    (law : ∀ᶠ y in 𝓝 F.base.coords,netCommonRate L (fun i=>(d i)⁻¹) X 1 y)
    (tangent : ∀ᶠ y in 𝓝 F.base.coords,X y n=0) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i,along X (netLapseForm L n i) y=0 := by
  have reg:=net.2.2.2.mono fun _ h=>h.1
  filter_upwards [eventually_eventually_nhds.mpr reg,physical_similarity_work_invariant inj net law,
    physical_leaf_tangent_transport n inj net law tangent] with y sm rates tr
  intro i
  have eq : netLapseForm L n i =ᶠ[𝓝 y] (fun z=>netLapse L n z*netD L i (L n) z) :=
    sm.mono fun z h=>net_lapse_first i n ((h n).differentiableAt (by decide))
  have df : DifferentiableAt ℝ (netD L i (L n)) y := by
    simp_rw [funext (netD_eq L i (L n))]
    exact (((sm.self_of_nhds i).neg.exp).mul (pd_smooth (sm.self_of_nhds n) i)).differentiableAt (by decide)
  change fderiv ℝ _ y (X y)=0
  rw [eq.fderiv_eq]
  change along X (fun z=>netLapse L n z*netD L i (L n) z) y=0
  rw [net_rate_mul (f:=netLapse L n) X ((sm.self_of_nhds n).exp.differentiableAt (by decide)) df,(rates i n).1,tr.2.2];ring

/-- A closed tangential covector of Lie weight minus one has primitive
minus its evaluation on the field. The same primitive is already centered:
its derivative along the field is minus its value. -/
theorem proper_centered_primitive {n i j : Fin 3} {X : V → V} {A B : V → ℝ} {y : V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (normal : X y n=0)
    (dx : DifferentiableAt ℝ X y) (da : DifferentiableAt ℝ A y) (db : DifferentiableAt ℝ B y)
    (cross : pd j A y=pd i B y)
    (li : along X A y+A y*pd i X y i+B y*pd i X y j= -A y)
    (lj : along X B y+A y*pd j X y i+B y*pd j X y j= -B y) :
    let Z:=fun z=> -(A z*X z i+B z*X z j)
    pd i Z y=A y ∧ pd j Z y=B y ∧ along X Z y= -Z y := by
  intro Z
  have der (k) : pd k Z y= -(pd k A y*X y i+A y*pd k X y i+pd k B y*X y j+B y*pd k X y j) := by
    unfold pd Z
    rw [(((da.hasFDerivAt.mul (hasFDerivAt_pi'.mp dx.hasFDerivAt i)).add
      (db.hasFDerivAt.mul (hasFDerivAt_pi'.mp dx.hasFDerivAt j))).neg).fderiv]
    simp [pd];ring
  rw [show along X A y=_ from pole_tangent_read n i j ij ni nj A y (X y) normal] at li
  rw [show along X B y=_ from pole_tangent_read n i j ij ni nj B y (X y) normal] at lj
  have pi : pd i Z y=A y := by rw [der,←cross];linear_combination -li
  have pj : pd j Z y=B y := by rw [der,cross];linear_combination -lj
  refine ⟨pi,pj,?_⟩
  change fderiv ℝ Z y (X y)=_
  rw [pole_tangent_read n i j ij ni nj Z y (X y) normal,pi,pj];dsimp [Z];ring

end
end Ericksen.OneTwist
