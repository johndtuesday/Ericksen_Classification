import Ericksen.PolarFixedCapLabel

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Resolving a signed velocity component into axial and horizontal parts
bounds the axial director reading, with the same bound at either pole. -/
theorem pole_axial_reading_bound (v a : V) {r T B : ℝ}
    (height : 1/2≤|v 2|) (horizontal : ∀ j : Fin 2,|v j.castSucc|≤T*r)
    (unit : ∀ j,|a j|≤1) (read : |dot v a|≤B*r) : |a 2|≤2*(B+2*T)*r := by
  have eq : v 2*a 2=dot v a-v 0*a 0-v 1*a 1:=by simp [dot,dotProduct,Fin.sum_univ_three];ring
  have trans (j : Fin 2) : |v j.castSucc*a j.castSucc|≤T*r:=by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) (unit _)).trans (horizontal j)
  have h:=abs_sub (dot v a-v 0*a 0) (v 1*a 1)
  have k:=abs_sub (dot v a) (v 0*a 0)
  have est : |v 2| * |a 2|≤B*r+T*r+T*r:=by
    rw [←abs_mul,eq];exact h.trans (add_le_add (k.trans (add_le_add read (trans 0))) (trans 1))
  nlinarith only [est,mul_le_mul_of_nonneg_right height (abs_nonneg (a 2))]

/-- In one cap both nonselected principal directions have axial entries
of order radius. The constants precede the lifted shell point. -/
theorem pole_other_director_axial {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    {e i s δ B} (L : PoleIsolatedLabel g e i s δ B) :
    ∃ C : ℝ,0≤C ∧ ∀ z : poleSide e,poleSideRadius z≤s → ∀ j,j≠i →
      let f:=g.frame (poleUnitLabel z.val)
      |materialColumns f f.point j 2|≤C*poleSideRadius z := by
  refine ⟨2*(B+2*(1+|spinRate|)),by have:=L.bound;positivity,?_⟩;intro z hz j ne f
  have vel:=pole_shell_velocity_components g H z.val
  apply pole_axial_reading_bound (poleShellSpeeds g z.val).1 _ _ vel.2.1 (pole_ruler_entry_le_one (marked_director_grams f pos inj).1 j) (L.readings z hz j ne)
  rw [vel.1];exact pole_half_cap_height _ (hz.trans L.small)

/-- The entrywise polar orders for one physical material stress. Horizontal
block and axial diagonal errors are quadratic; the mixed blocks are linear. -/
def PoleProjectorBlocks {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S) (e : ℝ)
    (i : Fin 3) (s C : ℝ) : Prop :=
  ∀ z : poleSide e,poleSideRadius z≤s →
    let y:=poleUnitLabel z.val
    let A:=materialProjectorStress d (placed (g.frame y).chart) i (tubeLogPosition y)
    let r:=poleSideRadius z
    (∀ a b : Fin 2,|A a.castSucc b.castSucc|≤C*r^2) ∧ |A 2 2-1|≤C*r^2 ∧
      ∀ a : Fin 2,|A a.castSucc 2|≤C*r ∧ |A 2 a.castSucc|≤C*r

/-- The gap for the two complementary labels yields the linear and
quadratic blocks of the measured stress in the fixed Cartesian frame. -/
theorem pole_selected_projector_blocks {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    {e i s δ B} (L : PoleIsolatedLabel g e i s δ B) :
    ∃ C : ℝ,0≤C ∧ PoleProjectorBlocks g e i s C := by
  obtain ⟨K,pK,others⟩:=pole_other_director_axial pos inj g H L
  let C:=max (2*K^2) (2*K)
  refine ⟨C,(by positivity : 0≤2*K^2).trans (le_max_left ..),?_⟩;intro z hz y A r
  have pr : 0≤r:=(Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).le
  let f:=g.frame y
  let D:=materialColumns f f.point
  have stress : A=vecMulVec (D i) (D i):=by
    change materialProjectorStress d (placed (g.frame y).chart) i _=_
    rw [←g.mark];exact material_projector_at_mark f pos inj i
  obtain ⟨tr,ax,mix⟩:=pole_ruler_projector_blocks (marked_director_grams f pos inj).1 i (mul_nonneg pK pr) (others z hz)
  have quad : 2*(K*r)^2≤C*r^2:=by rw [mul_pow,←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _)
  have lin : 2*(K*r)≤C*r:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) pr
  rw [stress];refine ⟨fun a b=>(tr a b).trans quad,ax.trans quad,fun a=>⟨(mix a).trans lin,?_⟩⟩
  change |D i 2*D i a.castSucc|≤_;rw [mul_comm];exact (mix a).trans lin

end
end Ericksen.Plane.Dilation
