import Ericksen.SphereEquatorClutch
import Ericksen.CircleIndexExistence

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Cartesian Phase Frame Compatibility
open scoped ComplexConjugate

/-- A nonzero normal can avoid orthogonality to every member of a finite
set of physical unit vectors, including when the set is empty. -/
theorem finite_unit_normal (Z : Finset V) (unit : ∀ x∈Z,dot x x=1) :
    ∃ n : V,n≠0 ∧ ∀ x∈Z,dot n x≠0 := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨![1,0,0],fun h=>by simpa using congrFun h 0,by simp⟩
  | @insert x S fresh ih =>
    obtain ⟨n,nn,hn⟩:=ih (fun y hy=>unit y (Finset.mem_insert_of_mem hy))
    by_cases nx : dot n x=0
    · let v (t : ℝ) : V:=n+t • x
      have pair (t : ℝ) (y : V) : dot (v t) y=dot n y+t*dot x y := by
        simp [v,dot,Fin.sum_univ_three];ring
      have near (y) (hy : y∈S) : ∀ᶠ t in 𝓝 (0:ℝ), dot (v t) y≠0 := by
        simp_rw [pair]
        exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
          (isOpen_ne.mem_nhds (by simpa using hn y hy))
      have allNear:= (eventually_all_finset S).mpr near
      have positive : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t:=self_mem_nhdsWithin
      obtain ⟨t,ht,good⟩:=(positive.and
        (allNear.filter_mono nhdsWithin_le_nhds)).exists
      have hit : dot (v t) x≠0 := by simpa [pair,nx,unit x (Finset.mem_insert_self ..)] using ht.ne'
      refine ⟨v t,fun h=>hit (by rw [h];simp [dot]),?_⟩
      simpa only [Finset.forall_mem_insert] using And.intro hit good
    · exact ⟨n,nn,by simpa only [Finset.forall_mem_insert] using And.intro nx hn⟩

private theorem rot_pair {U : Mat} (o : U.transpose*U=1) (x y : V) :
    dot (U.mulVec x) (U.mulVec y)=dot x y := by
  change dotProduct _ _=_
  rw [dotProduct_mulVec,←mulVec_transpose,mulVec_mulVec,o,one_mulVec];rfl

/-- For any finite list of sphere marks an oriented orthogonal ruler exists
in which the entire equator misses the list. -/
theorem finite_sphere_free_equator (Z : Finset V) (unit : ∀ x∈Z,dot x x=1) :
    ∃ U : Mat,U.transpose*U=1 ∧ U.det=1 ∧
      ∀ z : ℂ,‖z‖=1 → U.mulVec (stereoMark false z)∉Z := by
  obtain ⟨n,nz,separates⟩:=finite_unit_normal Z unit
  obtain ⟨p,c,_,axis⟩:=OrbitPair.align_source_axis n nz
  refine ⟨p.Q,p.unit,p.proper,fun z rim bad=>separates _ bad ?_⟩
  rw [←axis]
  change dotProduct (_ • _) _=0
  rw [smul_dotProduct]
  change c*dot (p.Q.mulVec _) (p.Q.mulVec _)=0
  rw [rot_pair p.unit,(stereo_equator_marks rim).1]
  simp [dot,basisVector,Fin.sum_univ_three]

/-- Cartesian components of a field in the orthogonal ruler U. -/
def sphereFieldInRuler (U : Mat) (A : V → V) (x : V) : V :=
  U.transpose.mulVec (A (U.mulVec x))

/-- After a proper change of ruler avoiding all physical zeros, both
disk-boundary windings exist and sum to two. No local index, differentiability,
or supplied boundary argument is required. -/
theorem finite_sphere_boundary_indices (A : V → V) (Z : Finset V)
    (cont : ContinuousOn A {x | dot x x=1}) (tan : ∀ x,dot x x=1 → dot x (A x)=0)
    (zeros : ∀ x,x∈Z ↔ dot x x=1 ∧ A x=0) :
    ∃ (U : Mat) (i j : ℤ),U.transpose*U=1 ∧ U.det=1 ∧
      (∀ z : ℂ,‖z‖=1 → U.mulVec (stereoMark false z)∉Z) ∧
      hasCircleIndex (fun t=>stereoVelocity false (sphereFieldInRuler U A) (circleMap 0 1 t)) i ∧
      hasCircleIndex (fun t=>stereoVelocity true (sphereFieldInRuler U A) (circleMap 0 1 t)) j ∧ i+j=2 := by
  obtain ⟨U,o,det,free⟩:=finite_sphere_free_equator Z (fun x h=>((zeros x).mp h).1)
  let B:=sphereFieldInRuler U A
  have back (v : V) : U.mulVec (U.transpose.mulVec v)=v := by
    rw [mulVec_mulVec,mul_eq_one_comm.mp o,one_mulVec]
  have cB : ContinuousOn B {x | dot x x=1} :=
    (OrbitPair.SourcePose.linear U.transpose).continuous.comp_continuousOn
      (cont.comp (OrbitPair.SourcePose.linear U).continuous.continuousOn (fun x sx=>(rot_pair o x x).trans sx))
  have tB (x : V) (sx : dot x x=1) : dot x (B x)=0 := by
    rw [←rot_pair o x (B x)]
    change dot (U.mulVec x) (U.mulVec (U.transpose.mulVec _))=0
    rw [back];exact tan _ ((rot_pair o x x).trans sx)
  let loop (s : Bool) (t : ℝ):=stereoVelocity s B (circleMap 0 1 t)
  have reg (s : Bool) : Continuous (loop s):=(stereo_velocity_continuous s B cB).comp (continuous_circleMap _ _)
  have per (s : Bool) : Function.Periodic (loop s) (2*Real.pi):=fun t=>congrArg (stereoVelocity s B) (periodic_circleMap 0 1 t)
  have live (z : ℂ) (rim : ‖z‖=1) : stereoVelocity false B z≠0 := by
    intro bad
    let x:=stereoMark false z
    have hx:=stereo_mark_unit false z
    have zero:= (stereo_velocity_zero_iff false B z (tB _ hx)).mp bad
    have eq := congrArg U.mulVec zero
    change U.mulVec (U.transpose.mulVec (A (U.mulVec x)))=U.mulVec 0 at eq
    exact free z rim ((zeros _).mpr ⟨(rot_pair o x x).trans hx,by simpa only [back,mulVec_zero] using eq⟩)
  have south (t : ℝ) : loop true t≠0 := by
    let z:=circleMap 0 1 (-t)
    have rim : ‖z‖=1:=by simp [z]
    have flip : conj z=circleMap 0 1 t:=by simp [z,circleMap_zero,←Complex.exp_conj]
    have glue:=stereo_equator_transition B rim (tB _ (stereo_mark_unit false z))
    intro zero
    change stereoVelocity true B (circleMap 0 1 t)=0 at zero
    rw [flip,zero,mul_zero] at glue
    exact live z rim glue
  obtain ⟨j,hj,_⟩:=circle_index_exists_unique _ (reg true) (per true) south
  exact ⟨U,2-j,j,o,det,free,sphere_equator_complement_index B (fun z _=>tB _ (stereo_mark_unit false z)) j hj,
    hj,by omega⟩

end
end Ericksen.Plane.Dilation
