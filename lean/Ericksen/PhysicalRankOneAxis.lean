import Ericksen.ConeDirectorRegularity
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Compatibility
open Ericksen.Plane.Dilation (coneRadius)
open scoped ContDiff
noncomputable section

/-- Lemma C.4 excludes a physical radial shell at a nonzero principal
curvature. The missing derivative of that curvature is obtained from the
measured line projector and its director divergence. -/
theorem cone_radial_shell_impossible {F T n : V→V} {k p : V→ℝ} {Q : V→Mat} {t : ℝ} {x c c' : V}
    (pt : 0<t) (dt : t≠1) (sf : ContDiffAt ℝ 3 F x) (st : ContDiffAt ℝ 2 T x)
    (sn : ContDiffAt ℝ 2 n x) (sk : ContDiffAt ℝ 2 k x) (reg : ∀ i j,ContDiffAt ℝ 4 (fun q=>Q q i j) x)
    (fr : ∀ᶠ z in 𝓝 x,Q z=vecMulVec (n z) (n z) ∧ dot (T z) (T z)=1 ∧ dot (n z) (n z)=1 ∧ dot (n z) (T z)=0 ∧ k z=vectorDiv n z)
    (shell : coneShellGerm F T n k p t x c c') : False := by
  let r:=coneRadius c;let v:=fun z=>r z • T z;let m:=fun z=>r z • n z
  let K:=fun z=>r z*k z;let B:=fun z=> -r z*dot (Tilt.dir n n z) (T z)
  have higher:=cone_director_regularity reg sn.continuousAt (fr.mono fun _ z=>⟨z.1,z.2.2.1⟩)
  have regWork : ∀ᶠ q in 𝓝 x,ContDiffAt ℝ 3 K q ∧ ContDiffAt ℝ 2 B q ∧ ContDiffAt ℝ 2 v q ∧ DifferentiableAt ℝ m q:=by
    filter_upwards [shell,higher.eventually (by decide),st.eventually (by decide),fr.eventually_nhds] with q h n4 tt near
    exact cone_shell_work_regularity h.1 n4 tt (near.mono fun _ z=>z.2.2.2.2)
  have bracketLaw : ∀ᶠ z in 𝓝 x,bracket v m z=K z • v z-B z • m z:=by
    filter_upwards [shell] with z ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,br,_⟩;exact br
  have gauss:=cone_paired_gauss pt dt sf st sn sk (fr.mono fun _ z=>⟨z.2.1,z.2.2.1,z.2.2.2.1⟩) shell
  apply shell.self_of_nhds.2.1
  apply (shell_angular_work_obstruction regWork bracketLaw _).1
  filter_upwards [gauss,shell] with z h ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,work⟩
  exact ⟨h.2.2.1,h.2.2.2,by change along v K z+along m B z+2*K z*B z=0 at work;linarith only [work]⟩

/-- Every measured cone alternative with C⁴ strain gives a fixed unit
Cartesian vector in the repeated plane throughout an open germ. -/
theorem physical_parallel_of_cone {A : V→Mat} {F : V→V} {m s t : ℝ} {x : V}
    (reg : ∀ i j,ContDiffAt ℝ 4 (fun q=>A q i j) x) (alt : physicalConeAlternative A F m s t x) :
    ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 x,(simpleLineProjector m s (A q)).mulVec d=0 := by
  rcases alt with fixed|⟨pt,dt,T,n,k,p,c,c',st,sn,sk,sf,_,frame,shell⟩
  · exact fixed
  · exfalso;apply cone_radial_shell_impossible pt dt sf st sn sk _ frame shell
    intro i j
    exact (contDiffAt_const.mul (reg i j)).add contDiffAt_const

/-- The rank-one case of Proposition C.5 in both actual developments.
The only spectral input is the single fixed positive spatial spectrum.
Each nonplanarity test is imposed at its own physical mark. -/
theorem physical_paired_rank_one_axes (c : Chart) (inc : incompressible c) {m s : ℝ} (pm : 0<m) (ps : 0<s) (ds : m≠s)
    (spec : ∀ᶠ y in 𝓝 (placed c c.base.coords),∃ Q : Mat,Q.transpose*Q=1 ∧ spatialB c y=BlockStress.conjugate Q (diagonal ![m,m,s])) :
    (nonplanarProjector (spatialB c) m s (placed c c.base.coords) →
      ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 (placed c c.base.coords),(spatialB c q).mulVec d=m • d) ∧
    (nonplanarProjector (pullMetric (placed c)) m s c.base.coords →
      ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 c.base.coords,(pullMetric (placed c) q).mulVec d=m • d) := by
  obtain ⟨a,b⟩:=physical_paired_cone_alternatives c inc pm ps ds spec
  have finish {A : V→Mat} {F : V→V} {t : ℝ} {x : V} (reg : ∀ i j,ContDiffAt ℝ 4 (fun q=>A q i j) x) (alt : physicalConeAlternative A F m s t x) :
      ∃ d : V,dot d d=1 ∧ ∀ᶠ q in 𝓝 x,(A q).mulVec d=m • d := by
    obtain ⟨d,unit,h⟩:=physical_parallel_of_cone reg alt
    exact ⟨d,unit,h.mono fun _ eq=>(projector_kernel_iff m s ds _ _).mp eq⟩
  exact ⟨fun h=>finish (fun i j=>((strain_entries_smooth c _ (c.mapsTo _ c.hasBase) i j).1).of_le (by decide)) (a h),
    fun h=>finish (fun i j=>(CylinderModes.material_gram_smooth c c.hasBase i j).of_le (by decide)) (b h)⟩

end
end Ericksen.Repeated
