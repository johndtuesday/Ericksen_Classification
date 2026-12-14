import Ericksen.SphereDirectorSignLift

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility

/-- Action of a director projector on an arbitrary physical vector. -/
theorem line_projector_vector (e : V → V) (x v : V) :
    (Tilt.tensor e e x).mulVec v=dot (e x) v • e x := by
  ext i;change ∑ j,(e x i*e x j)*v j=(∑ j,e x j*v j)*e x i
  rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring

/-- A projector with local unit representatives fixes its image and has a
unit fixed vector at every sphere mark. -/
theorem sphere_projector_image (P : V → Mat) (g : sphereProjectorGerms P) (x : V) (hx : dot x x=1) :
    (∀ v,(P x).mulVec ((P x).mulVec v)=(P x).mulVec v) ∧
    ∃ u,dot u u=1 ∧ (P x).mulVec u=u := by
  obtain ⟨e,_,h⟩:=g x hx
  obtain ⟨one,eq⟩:=h.self_of_nhds
  rw [eq]
  constructor
  · intro v;rw [line_projector_vector e x v,mulVec_smul,line_projector_vector,one,one_smul]
  · exact ⟨e x,one,by rw [line_projector_vector,one,one_smul]⟩

/-- Continuity of the physical projector in operator norm at sphere marks
follows from a single local analytic representative there. -/
theorem sphere_projector_operator_regular (P : V → Mat) (g : sphereProjectorGerms P)
    (x : V) (hx : dot x x=1) : ContinuousAt (fun y=>Cartesian.linear (P y)) x := by
  obtain ⟨e,ae,h⟩:=g x hx
  let L : Mat →ₗ[ℝ] (V →L[ℝ] V) :=
    { toFun:=Cartesian.linear
      map_add' := by intro a b;ext v i;simp [Cartesian.linear_apply,add_mulVec]
      map_smul' := by intro a b;ext v i;simp [Cartesian.linear_apply,smul_mulVec_assoc] }
  have ce : ContinuousAt (Tilt.tensor e e) x:=continuousAt_pi.mpr fun i=>continuousAt_pi.mpr
    fun j=>(continuousAt_pi.mp ae.continuousAt i).mul (continuousAt_pi.mp ae.continuousAt j)
  exact L.toContinuousLinearMap.continuous.continuousAt.comp (ce.congr (h.mono fun _ hy=>hy.2.symm))

/-- Two unit vectors fixed by one rank-one orthogonal projector differ
by the sign of their inner product. -/
theorem projector_unit_pair (P : V → Mat) (g : sphereProjectorGerms P) (x : V) (hx : dot x x=1)
    (u v : V) (hu : dot u u=1) (hv : dot v v=1) (pu : (P x).mulVec u=u) (pv : (P x).mulVec v=v) :
    (dot u v=1 ∨ dot u v= -1) ∧ u=dot u v • v := by
  obtain ⟨e,_,h⟩:=g x hx
  obtain ⟨one,eq⟩:=h.self_of_nhds
  rw [eq,line_projector_vector] at pu pv
  let a:=dot (e x) u
  let b:=dot (e x) v
  have pair (s t : ℝ) : dot (s • e x) (t • e x)=s*t:=by
    change dotProduct (_ • _) (_ • _)=_
    rw [smul_dotProduct,dotProduct_smul];change s*(t*dot (e x) (e x))=_
    rw [one,mul_one]
  have aa : a*a=1:=(pair a a).symm.trans (by simpa only [a,pu] using hu)
  have bb : b*b=1:=(pair b b).symm.trans (by simpa only [b,pv] using hv)
  have ab : dot u v=a*b:=by simpa only [a,b,pu,pv] using pair a b
  constructor
  · rw [ab];have sq : (a*b)^2=1:=by linear_combination (b*b)*aa+bb
    rcases sq_eq_one_iff.mp sq with h|h <;> tauto
  · rw [ab,←pv,smul_smul];change u=(a*b*b) • e x
    rw [mul_assoc,bb,mul_one];exact pu.symm

end
end Ericksen.Plane.Dilation
