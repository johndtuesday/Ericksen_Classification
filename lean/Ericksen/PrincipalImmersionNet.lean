import Ericksen.PrincipalParameterChart
import Ericksen.PrincipalSurfaceAlternatives

namespace Ericksen.Variable
open Set Metric Filter Topology Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Principal directions on an arbitrary parameter domain. The ambient
tangent vectors and the normal are orthonormal. The shape equation is
measured by differentiating the actual normal, and unit speed is measured
by differentiating the actual position. No coordinate alignment is imposed. -/
structure PrincipalDirectionGerm (X : P→V) (e : Fin 3→P→V) (v : Fin 2→P→P) (k : Fin 2→ℝ) (z : P) : Prop where
  position : ContDiffAt ℝ ∞ X z
  frame : ∀ i,ContDiffAt ℝ ∞ (e i) z
  direction : ∀ i,ContDiffAt ℝ ∞ (v i) z
  unit : ∀ᶠ y in 𝓝 z,gram (fun j=>e j y) (fun _=>1)
  measured : ∀ᶠ y in 𝓝 z,∀ i,fderiv ℝ X y (v i y)=e i.castSucc y ∧
    fderiv ℝ (e 2) y (v i y)=(-k i) • e i.castSucc y

/-- The parameter directions measured as orthogonal unit tangents are
necessarily transverse at the mark. -/
theorem measured_principal_transverse {X e v k z} (p : PrincipalDirectionGerm X e v k z) :
    v 0 z 0*v 1 z 1-v 0 z 1*v 1 z 0≠0 := by
  let a:=v 0 z
  let b:=v 1 z
  let D:=fderiv ℝ X z
  have da : D a=e 0 z := (p.measured.self_of_nhds 0).1
  have db : D b=e 1 z := (p.measured.self_of_nhds 1).1
  have oo : dot (e 0 z) (e 1 z)=0 := by simpa using p.unit.self_of_nhds 0 1
  have aa : dot (e 0 z) (e 0 z)=1 := by simpa using p.unit.self_of_nhds 0 0
  have bb : dot (e 1 z) (e 1 z)=1 := by simpa using p.unit.self_of_nhds 1 1
  intro h
  change a 0*b 1-a 1*b 0=0 at h
  have same (j : Fin 2) : b j • a=a j • b := by
    ext i;fin_cases i <;> fin_cases j <;> simp [Pi.smul_apply] <;> linarith
  have bz (j : Fin 2) : b j=0 := by
    have eq:=congrArg D (same j)
    rw [map_smul,map_smul,da,db] at eq
    have test:=congrArg (axisForm (e 0 z)) eq
    rw [map_smul,map_smul,axisForm_apply,axisForm_apply,aa,oo] at test
    simpa using test
  have bzero : b=0 := funext bz
  rw [bzero,map_zero] at db
  rw [←db] at bb
  simp [dot] at bb

/-- Starting in arbitrary surface parameters with smooth measured principal
directions, obtain the actual constant principal net on a positive-radius
connected ball. The parametrization and its inverse are smooth at the
marks, and both use the same orientation of each principal direction. -/
theorem principal_immersion_net {X e v k z} (p : PrincipalDirectionGerm X e v k z) :
    ∃ (s : PartialHomeomorph P P) (h : Fin 2→P→ℝ) (r : ℝ),0<r ∧ 0∈s.source ∧ s 0=z ∧
      ContDiffAt ℝ ∞ s 0 ∧ ContDiffAt ℝ ∞ s.symm z ∧
      ConstantPrincipalNet (ball 0 r) (X ∘ s) (fun j=>e j ∘ s) h k := by
  obtain ⟨s,h,mem,base,ss,si,hs,dirs⟩:=principal_parameter_chart p.direction (measured_principal_transverse p)
  have tend : Tendsto s (𝓝 0) (𝓝 z) := base ▸ ss.continuousAt.tendsto
  have pos : ContDiffAt ℝ ∞ (X ∘ s) 0 := (base ▸ p.position).comp (f:=s) 0 ss
  have fr (j) : ContDiffAt ℝ ∞ (e j ∘ s) 0 := (base ▸ p.frame j).comp (f:=s) 0 ss
  have data : ∀ᶠ t in 𝓝 (0:P),ContDiffAt ℝ 2 (X ∘ s) t ∧ (∀ j,ContDiffAt ℝ 2 (e j ∘ s) t) ∧
      gram (fun j=>e j (s t)) (fun _=>1) ∧ ∀ i,DifferentiableAt ℝ (h i) t ∧ 0<h i t ∧
      surfacePartial i (X ∘ s) t=h i t • e i.castSucc (s t) ∧
      surfacePartial i (e 2 ∘ s) t=(-k i) • surfacePartial i (X ∘ s) t := by
    filter_upwards [(contDiffAt_infty.mp pos 2).eventually (by decide),
      Filter.eventually_all.mpr (fun j=>(contDiffAt_infty.mp (fr j) 2).eventually (by decide)),
      tend p.unit,tend p.measured,dirs,(contDiffAt_infty.mp ss 1).eventually (by decide),
      tend ((contDiffAt_infty.mp p.position 1).eventually (by decide)),
      tend ((contDiffAt_infty.mp (p.frame 2) 1).eventually (by decide)),
      Filter.eventually_all.mpr (fun i=>(contDiffAt_infty.mp (hs i).1 1).eventually (by decide))]
      with t st se gr m d ds dx dn dh
    change ContDiffAt ℝ 1 X (s t) at dx
    change ContDiffAt ℝ 1 (e 2) (s t) at dn
    refine ⟨st,se,gr,fun i=>⟨(dh i).differentiableAt (by decide),(d i).1,?_⟩⟩
    unfold surfacePartial
    rw [fderiv_comp t (dx.differentiableAt (by decide)) (ds.differentiableAt (by decide)),
      fderiv_comp t (dn.differentiableAt (by decide)) (ds.differentiableAt (by decide))]
    simp only [ContinuousLinearMap.comp_apply]
    rw [show fderiv ℝ s t (basisVector i)=_ from (d i).2,map_smul,map_smul,(m i).1,(m i).2]
    exact ⟨rfl,smul_comm ..⟩
  obtain ⟨r,hr,all⟩:=Metric.mem_nhds_iff.mp data
  exact ⟨s,h,r,hr,mem,base,ss,si,⟨fun y hy=>(all hy).1,fun j y hy=>(all hy).2.1 j,
    fun i y hy=>⟨((all hy).2.2.2 i).1,((all hy).2.2.2 i).2.1⟩,fun y hy=>(all hy).2.2.1,
    fun i y hy=>((all hy).2.2.2 i).2.2.1,fun i y hy=>((all hy).2.2.2 i).2.2.2⟩⟩

/-- Distinct constant principal curvatures force a fixed circular cylinder
on a neighborhood in the original parameter domain, including the
description of every signed normal offset. -/
theorem principal_immersion_cylinder {X e v k z} (p : PrincipalDirectionGerm X e v k z) (ne : k 0≠k 1) :
    ∃ i j : Fin 2,k i≠0 ∧ k j=0 ∧ ∃ C T : V,dot T T=1 ∧ ∀ᶠ y in 𝓝 z,∃ a : ℝ,dot T (e 2 y)=0 ∧
      ∀ ρ : ℝ,X y+ρ • e 2 y=C+a • T+(ρ-(k i)⁻¹) • e 2 y ∧
        dot (X y+ρ • e 2 y-(C+a • T)) (X y+ρ • e 2 y-(C+a • T))=(ρ-(k i)⁻¹)^2 := by
  obtain ⟨s,h,r,hr,mem,base,_,si,net⟩:=principal_immersion_net p
  obtain ⟨i,j,hi,hj,C,T,unit,law⟩:=distinct_principal_net_is_cylindrical net isOpen_ball
    (convex_ball _ _).isPreconnected ne (mem_ball_self hr)
  have back : s.symm z=0 := base ▸ s.left_inv mem
  have tend : Tendsto s.symm (𝓝 z) (𝓝 0) := back ▸ si.continuousAt.tendsto
  have target : z∈s.target := base ▸ s.map_source mem
  refine ⟨i,j,hi,hj,C,T,unit,?_⟩
  filter_upwards [s.open_target.mem_nhds target,tend (ball_mem_nhds _ hr)] with y hy ht
  simpa only [Function.comp_apply,s.right_inv hy] using law (s.symm y) ht

end
end Ericksen.Variable
