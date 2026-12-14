import Ericksen.CenteredRotationFlow

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Strain expressed in a rigidly transported row frame at the moving point. -/
def orbitGramReading (g : Generator 0) (T : V → Mat) (B : Mat) (x : V) (t : ℝ) :=
  BlockStress.conjugate (orbitRuler g B t) (T (act g t x))

/-- Continuity of a strain reading along the rotating frame, including at
a point where the signed angular shear vanishes. -/
theorem orbit_gram_continuous (g : Generator 0) (T : V → Mat) (B : Mat) (x : V) (ct : ContinuousAt T x) :
    ContinuousAt (orbitGramReading g T B x) 0 := by
  have tend : Tendsto (fun t=>act g t x) (𝓝 0) (𝓝 x):=by simpa only [act_zero] using (act_time g 0 x).continuousAt.tendsto
  have cb : ContinuousAt (orbitRuler g B) 0:=continuousAt_pi.mpr fun i=>(rotate_time g 0 (B i)).continuousAt
  have mt : ContinuousAt (fun t=>T (act g t x)) 0:=by
    simpa only [ContinuousAt,act_zero] using ct.tendsto.comp tend
  have bt : ContinuousAt (fun t=>(orbitRuler g B t).transpose) 0:=
    (continuous_id.matrix_transpose : Continuous (fun M : Mat=>M.transpose)).continuousAt.comp cb
  exact (cb.mul mt).mul bt

/-- Along the centered orbit the transported first row is radial and the
transported third row is a fixed nonzero multiple of the rotation velocity. -/
theorem orbit_radial_ruler (g : Generator 0) (p x : V) (r k : ℝ) (B : Mat)
    (center : g.field p=0) (rad : x=p+r • B 0) (vel : g.field x=k • B 2) (t : ℝ) :
    act g t x=p+r • orbitRuler g B t 0 ∧ g.field (act g t x)=k • orbitRuler g B t 2 := by
  constructor
  · rw [rotation_about_center g p center,show x-p=r • B 0 by rw [rad];abel,map_smul];rfl
  · rw [velocity_transport,vel,map_smul];rfl

/-- For any radial orthonormal frame whose last row is tangent to the
levels, the two radial readings fix its first entry and squared mixed entry. -/
theorem radial_observation_entries (T : V → Mat) (p y : V) {r : ℝ} (hr : 0<r) (E : Mat)
    (ort : E.transpose*E=1) (rad : y=p+r • E 0)
    (transverse : dot (coneGradient T p y) (E 2)=0) :
    let G:=BlockStress.conjugate E (T y)
    G 0 0=coneReading T p y ∧ G 2 0=0 ∧ (2*G 1 0)^2=(coneSpeed T p y)^2 := by
  obtain ⟨a,b,c⟩:=cone_gradient_readings T p hr E ort
  have b1:=b 1
  rw [←rad] at a b1 c
  let G:=BlockStress.conjugate E (T y)
  have ge : sphereGram T p r E=G:=by simp only [sphereGram,G,←rad]
  rw [ge] at a b1 c
  change dot (coneGradient T p y) (E 2)=2*G 2 0 at b1
  have zero : G 2 0=0:=by linarith
  refine ⟨a.symm,zero,?_⟩
  simpa [gradientSquare,Fin.sum_univ_two,angularCovector,zero] using c.symm

/-- A transverse source rotation gives a vanishing radial mixed entry
in the transported frame, with no condition on the other angular shear. -/
theorem orbit_gradient_transverse (T : V → Mat) (p y : V) (g : Generator 0) (v : V) {k : ℝ}
    (nk : k≠0) (vel : g.field y=k • v) (hr : 0<coneRadius p y) (hv : 0<coneSpeed T p y)
    (tangent : ∃ c : ℝ,c≠0 ∧ g.field y=c • sphereField T p 1 y) :
    dot (coneGradient T p y) v=0 := by
  obtain ⟨ort,_,gr⟩:=cone_frame_orthogonal T p y hr hv
  obtain ⟨c,_,eq⟩:=tangent
  have null : dot (coneGradient T p y) (g.field y)=0:=by
    rw [eq,gr];change dotProduct (_ • _) (c • (coneRadius p y • coneFrame T p y 2))=0
    rw [dotProduct_smul,dotProduct_smul,smul_dotProduct]
    have on : dotProduct (coneFrame T p y 1) (coneFrame T p y 2)=0:=by simpa using sphere_row_dot ort 1 2
    simp [on]
  rw [vel] at null
  change dotProduct _ (k • v)=0 at null
  rw [dotProduct_smul] at null
  exact (mul_eq_zero.mp null).resolve_left nk

end
end Ericksen.Plane.Dilation
