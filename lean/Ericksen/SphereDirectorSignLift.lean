import Ericksen.RegularSpherePrincipalTwist

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Set Filter Topology Matrix Phase Frame Cartesian Compatibility

/-- A line projector has local analytic unit representatives in ambient
neighborhoods of every point on the unit sphere. -/
def sphereProjectorGerms (P : V → Mat) : Prop :=
  ∀ x,dot x x=1 → ∃ e : V → V,AnalyticAt ℝ e x ∧
    (∀ᶠ y in 𝓝 x,dot (e y) (e y)=1 ∧ P y=Tilt.tensor e e y)

/-- Project a radially extended choice of orientation into the actual
physical projector at y, then normalize using the Cartesian length. -/
def signedSphereDirector (P : V → Mat) (v : V → V) (y : V) : V :=
  let t:=(P y).mulVec (v ((normRadius y)⁻¹ • y))
  (normRadius t)⁻¹ • t

/-- Near a sphere mark the normalized projected orientation is identically
one of the two signs of a given local unit director. Relative continuity
of the test vector on the sphere and a nonzero projection at the mark suffice. -/
theorem signed_director_agrees_near (P : V → Mat) (v e : V → V) (x : V) (on : dot x x=1)
    (cv : ContinuousOn v {x | dot x x=1}) (transverse : (P x).mulVec (v x)≠0)
    (ce : ContinuousAt e x) (repr : ∀ᶠ y in 𝓝 x,dot (e y) (e y)=1 ∧ P y=Tilt.tensor e e y) :
    signedSphereDirector P v =ᶠ[𝓝 x] e ∨ signedSphereDirector P v =ᶠ[𝓝 x] -e := by
  let N:=fun y : V=>(normRadius y)⁻¹ • y
  have nx : x≠0:=by rintro rfl;simp [dot] at on
  have base : N x=x:=by simp [N,normRadius,on]
  have cN : ContinuousAt N x:=((director_radius_regular (radial_projection_unit nx).1 1).continuousAt.inv₀
    (radial_projection_unit nx).1.ne').smul continuousAt_id
  have tv : ContinuousAt (v ∘ N) x:=by
    have valid : N x∈{x | dot x x=1}:=by rw [base];exact on
    exact (cv (N x) valid).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨cN,(show ∀ᶠ y in 𝓝 x,y≠0 from isOpen_ne.mem_nhds nx).mono fun y ny=>(radial_projection_unit ny).2⟩)
  let a:=fun y=>dot (e y) (v (N y))
  have term (i : Fin 3) : ContinuousAt (fun y=>e y i*v (N y) i) x:=
    ((continuous_apply i).continuousAt.comp ce).mul ((continuous_apply i).continuousAt.comp tv)
  have ca : ContinuousAt a x:=by simpa [a,dot,Fin.sum_univ_three] using ((term 0).add (term 1)).add (term 2)
  have action (y : V) : (Tilt.tensor e e y).mulVec (v (N y))=a y • e y:=by
    ext i;change ∑ j,(e y i*e y j)*v (N y) j=(∑ j,e y j*v (N y) j)*e y i
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring
  have non : a x≠0:=by
    intro az;apply transverse
    rw [repr.self_of_nhds.2];simpa only [base,az,zero_smul] using action x
  have length (t : ℝ) (u : V) (hu : dot u u=1) : normRadius (t • u)=|t|:=by
    change Real.sqrt (dotProduct (t • u) (t • u))=_
    rw [smul_dotProduct,dotProduct_smul]
    change Real.sqrt (t*(t*dot u u))=_
    rw [hu,mul_one,←sq,Real.sqrt_sq_eq_abs]
  have germ : ∀ᶠ y in 𝓝 x,signedSphereDirector P v y=(|a y|⁻¹*a y) • e y:=by
    filter_upwards [repr] with y hy
    change (normRadius ((P y).mulVec (v (N y))))⁻¹ • ((P y).mulVec (v (N y)))=_
    rw [hy.2,action,length _ _ hy.1,smul_smul]
  rcases lt_or_gt_of_ne non with neg|pos
  · right
    filter_upwards [germ,ca.eventually (gt_mem_nhds neg)] with y hy hn
    rw [hy,abs_of_neg hn,inv_neg,neg_mul,inv_mul_cancel₀ hn.ne,neg_one_smul,Pi.neg_apply]
  · left
    filter_upwards [germ,ca.eventually (lt_mem_nhds pos)] with y hy hp
    rw [hy,abs_of_pos hp,inv_mul_cancel₀ hp.ne',one_smul]

/-- A merely continuous transverse orientation on the sphere produces one
ambient field which is analytic at every sphere mark, unit on a neighborhood
there, and realizes the specified projector as a germ. -/
theorem sphere_analytic_director_of_continuous_orientation (P : V → Mat) (germs : sphereProjectorGerms P)
    (v : V → V) (cv : ContinuousOn v {x | dot x x=1}) (nz : ∀ x,dot x x=1 → (P x).mulVec (v x)≠0) :
    let E:=signedSphereDirector P v
    ∀ x,dot x x=1 → AnalyticAt ℝ E x ∧ ∀ᶠ y in 𝓝 x,dot (E y) (E y)=1 ∧ P y=Tilt.tensor E E y := by
  intro E x hx
  obtain ⟨e,ae,repr⟩:=germs x hx
  rcases signed_director_agrees_near P v e x hx cv (nz x hx) ae.continuousAt repr with same|flip
  · refine ⟨ae.congr same.symm,?_⟩
    filter_upwards [same,repr] with y hy h
    change E y=e y at hy
    refine ⟨hy.symm ▸ h.1,h.2.trans ?_⟩
    ext i j;change e y i*e y j=E y i*E y j;rw [hy]
  · refine ⟨ae.neg.congr flip.symm,?_⟩
    filter_upwards [flip,repr] with y hy h
    change E y= -e y at hy
    constructor
    · rw [hy]; exact (neg_dotProduct_neg (e y) (e y)).trans h.1
    · apply h.2.trans
      ext i j;change e y i*e y j=E y i*E y j;rw [hy];simp

end
end Ericksen.Plane.Dilation
