import Ericksen.MeridianEulerKernel

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility

/-- A real linear dependence between the radial and axial velocities
in the seventeen measured state coordinates. -/
def meridianStateRankLoss (d : V) (G : ℝ) (x : AugmentedIndex → ℝ) : Prop :=
  ∃ a b : ℝ,(a≠0 ∨ b≠0) ∧ ∀ j : Fin 17,
    a*stateField d G 0 x (.inl j)+b*stateField d G 1 x (.inl j)=0

/-- A normalized affine relation on the measured rows constructs a cylinder
in the chart of the specified physical representative, via its unit-rate motion. -/
theorem meridian_pencil_cylinder {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (s t : Generator 0) {G r : ℝ} (hr : r≠0) (q : ℝ) (ns : s.spin≠0) (nt : t.spin≠0)
    (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0) (off : s.field f.chart.base.coords≠0)
    (push : forwardMatch f s t)
    (slope : forceSlope (placed f.chart) s f.chart.base.coords≠0 ∨ forceSlope (inverseCoord f.chart) t f.point≠0)
    (rel : ∀ j : Fin 17,stateField d G 0 (normMark f t r) (.inl j)+q*stateField d G 1 (normMark f t r) (.inl j)=0) :
    Nonempty (MarkedCylinder f.chart) := by
  obtain ⟨D,E,hom⟩ := meridian_pencil_matched_similarity f pos inj t hr q rel
  exact cylinder_of_matched_killing_rank f pos inj s t ns nt ps pt off push slope
    (proper_similarity_forces_second_killing f pos inj D E s t one_ne_zero ns off hom push)

/-- At a positive simple spectrum and nonzero pressure pair, either kind of
rank loss realizes a regular cylinder with the original twenty entries and data. -/
theorem actual_rank_loss_cylinder {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (mem : x∈actualLocus d G H k l) (slope : k≠0 ∨ l≠0)
    (dep : meridianStateRankLoss d G x) : cylinderWitnessMark d G H k l x := by
  obtain ⟨a,b,nonzero,eq⟩ := dep
  by_cases ha : a=0
  · have hb := nonzero.resolve_left (not_not_intro ha)
    exact actual_axial_slots_cylinder pos inj mem slope (fun j =>
      (mul_eq_zero.mp (by simpa only [ha,zero_mul,zero_add] using eq j)).resolve_left hb)
  obtain ⟨f,s,t,r,pr,ns,nt,sg,tg,ps,pt,push,rad,ks,ls,m⟩ := mem
  refine ⟨f,s,t,r,pr,ns,nt,sg,tg,ps,pt,push,rad,ks,ls,m,?_⟩
  subst x
  apply meridian_pencil_cylinder f pos inj s t pr.ne' (G:=G) (b/a) ns nt ps pt
    (measured_rotation_off_axis s _ pr.ne' ns (sg.symm ▸ rad)) push (by simpa only [ks,ls] using slope)
  intro j
  field_simp
  linear_combination eq j

/-- On the actual fixed-data set a loss of meridian rank, a regular cylinder
witness, and vanishing of all twenty radial coordinates are equivalent. -/
theorem actual_meridian_rank_criterion {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (mem : x∈actualLocus d G H k l) (slope : k≠0 ∨ l≠0) :
    (meridianStateRankLoss d G x ↔ cylinderWitnessMark d G H k l x) ∧
    (cylinderWitnessMark d G H k l x ↔ stateField d G 0 x=0) := by
  have loss (zero : stateField d G 0 x=0) : meridianStateRankLoss d G x :=
    ⟨1,0,Or.inl one_ne_zero,fun j => by simp [zero]⟩
  exact ⟨⟨actual_rank_loss_cylinder pos inj mem slope,fun c => loss (cylinder_witness_zero pos inj c)⟩,
    ⟨cylinder_witness_zero pos inj,fun h => actual_rank_loss_cylinder pos inj mem slope (loss h)⟩⟩

/-- A full field relation with nonzero axial coefficient and normalized radial
coefficient one forces both fields to vanish at that very mark. -/
theorem actual_nonzero_pencil_stationary {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {G H k l x} (mem : x∈actualLocus d G H k l) (slope : k≠0 ∨ l≠0)
    {q : ℝ} (hq : q≠0) (rel : stateField d G 0 x=q • stateField d G 1 x) :
    stateField d G 0 x=0 ∧ stateField d G 1 x=0 := by
  have loss : meridianStateRankLoss d G x := ⟨1,-q,Or.inl one_ne_zero,fun j => by
    rw [rel]; simp only [one_mul,Pi.smul_apply,smul_eq_mul,neg_mul]; ring⟩
  have zero := cylinder_witness_zero pos inj (actual_rank_loss_cylinder pos inj mem slope loss)
  exact ⟨zero,(smul_eq_zero.mp (rel.symm.trans zero)).resolve_left hq⟩

end
end Ericksen.Plane.CylinderModes
