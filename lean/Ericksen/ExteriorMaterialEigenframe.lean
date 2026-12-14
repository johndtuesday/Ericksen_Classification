import Ericksen.PositiveProjectionFrame

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Frame Phase Cartesian Matrix ScrewExterior
attribute [local instance] exteriorMatrixMetric

/-- In three dimensions simultaneous reversal of all principal columns chooses
a proper reference ruler without changing the ordered spectral tensor. -/
theorem proper_reference_frame {d : V} {M : Mat}
    (orbit : ∃ Q : Mat,Q.transpose*Q=1 ∧ M=BlockStress.conjugate Q (diagonal d)) :
    ∃ Q : Mat,Q.transpose*Q=1 ∧ Q.det=1 ∧ M=BlockStress.conjugate Q (diagonal d) := by
  obtain ⟨Q,unit,rfl⟩ := orbit
  by_cases p : Q.det=1
  · exact ⟨Q,unit,p,rfl⟩
  · have neg : Q.det= -1 := by
      have sq := BlockStress.det_square Q unit
      rcases mul_eq_zero.mp (show (Q.det-1)*(Q.det+1)=0 by nlinarith only [sq]) with h|h
      · exact (p (by linarith)).elim
      · linarith
    refine ⟨-Q,by simpa using unit,?_,by simp [BlockStress.conjugate]⟩
    norm_num [Matrix.det_neg,neg]

/-- Positive-projection choice of ordered signed material eigenvectors over
one exterior tail. Rows are expressed in the physical cylindrical basis. The
same reference ruler gives the signs, unit normalization and uniform limit. -/
structure ExteriorMaterialEigenframe {r : ℝ} (d : V) (C : Domain r → Mat) (M : Mat) where
  reference : Mat
  orthogonal : reference.transpose*reference=1
  proper : reference.det=1
  referenceTensor : M=BlockStress.conjugate reference (diagonal d)
  radius : ℝ
  continuous : ContinuousOn (fun u=>anchoredRows d reference (C u)) {u : Domain r | radius≤u.val 0}
  exactFrame : ∀ u : Domain r,radius≤u.val 0 →
    let E := anchoredRows d reference (C u)
    E*E.transpose=1 ∧ E.det=1 ∧ C u*E.transpose=E.transpose*diagonal d ∧
      ∀ i,0<dotProduct (E i) (reference.transpose i)
  uniform : ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 →
    dist (anchoredRows d reference (C u)) reference.transpose<ε

/-- A single proper signed frame exists over the whole exterior tail of any
continuous, eventually physical tensor that converges uniformly to one block.
Its entries are evaluations of the explicit normalized spectral projectors. -/
theorem signed_frame_from_uniform_tensor {d : V} {r : ℝ} (C : C(Domain r,Mat)) (M : Mat)
    (inj : Function.Injective d)
    (orbit : ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 →
      ∃ Q : Mat,Q.transpose*Q=1 ∧ C u=BlockStress.conjugate Q (diagonal d))
    (conv : ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 → dist (C u) M<ε) :
    Nonempty (ExteriorMaterialEigenframe d C M) := by
  obtain ⟨Q,unit,proper,frame⟩ := proper_reference_frame (uniform_spectral_limit_frame C M orbit conv)
  have base := anchor_at_reference d inj Q unit
  rw [←frame] at base
  have positive (i : Fin 3) : 0<anchorWeight d Q M i := by rw [base.1 i]; exact zero_lt_one
  have ct := anchored_rows_continuous_at d Q M positive
  have weight : ∀ᶠ Z in 𝓝 M,∀ i,0<anchorWeight d Q Z i := Filter.eventually_all.mpr fun i =>
    (anchor_weight_continuous d Q i).continuousAt.eventually (Ioi_mem_nhds (positive i))
  have detp : 0<(anchoredRows d Q M).det := by rw [base.2,det_transpose,proper];exact zero_lt_one
  have orient : ∀ᶠ Z in 𝓝 M,0<(anchoredRows d Q Z).det :=
    (continuous_id.matrix_det.continuousAt.comp ct).eventually (Ioi_mem_nhds detp)
  obtain ⟨η,pη,near⟩ := Metric.mem_nhds_iff.mp (weight.and orient)
  obtain ⟨B,inBall⟩ := conv η pη
  obtain ⟨R,on⟩ := orbit
  have ok (u : Domain r) (far : max B R≤u.val 0) :=
    near (show C u∈ball M η from inBall u ((le_max_left _ _).trans far))
  refine ⟨⟨Q,unit,proper,frame,max B R,?_,?_,?_⟩⟩
  · intro u hu
    exact ((anchored_rows_continuous_at d Q (C u) (ok u hu).1).comp C.continuous.continuousAt).continuousWithinAt
  · intro u far
    have properties := anchored_rows_spectral inj Q (C u) (on u ((le_max_right _ _).trans far)) (ok u far).1
    dsimp only at properties ⊢
    have det := congrArg Matrix.det properties.1
    simp only [det_mul,det_transpose,det_one] at det
    exact ⟨properties.1,by nlinarith [show 0<(anchoredRows d Q (C u)).det from (ok u far).2],properties.2⟩
  · intro ε pe
    obtain ⟨δ,pδ,tube⟩ := Metric.continuousAt_iff.mp ct ε pe
    obtain ⟨T,close⟩ := conv δ pδ
    exact ⟨T,fun u hu=>base.2 ▸ tube (close _ hu)⟩

/-- From an actual matched angular germ, the signed ordered material
eigenframe exists on one entire exterior target tail, uniformly in its axial
label, with no sign choice for individual physical representatives. -/
theorem physical_exterior_signed_eigenframe {d : V} {r : ℝ} (g : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0)
    {q : V} (m : PhysicalMeridian t q g.point) (axis : t.rotation (t.field q)=0) (push : forwardMatch g s t)
    (hr : 0≤r) (base : r<m.radius) (eligible : DimensionBound d ∨ forceSlope (placed g.chart) s g.chart.base.coords=0) :
    let k := forceSlope (placed g.chart) s g.chart.base.coords
    let l := forceSlope (inverseCoord g.chart) t g.point
    ∃ (A : PhysicalScrewTail g s t m base) (j : Fin 3),l= -(d j*k) ∧
      Nonempty (ExteriorMaterialEigenframe d A.gramMap (screwLimitBlock d (dot s.spin s.spin) (dot t.spin t.spin) k j)) := by
  obtain ⟨A,j,slope,conv⟩ := physical_exterior_uniform_tensor g pos inj s t ss ts m axis push hr base eligible
  exact ⟨A,j,slope,signed_frame_from_uniform_tensor A.gramMap _ inj (screw_tail_spectral_orbit A pos inj ss ts axis) conv⟩

/-- The positive-component requirement determines every row uniquely among
orthogonal ordered eigenframes of the same simple tensor. -/
theorem anchored_rows_unique {d : V} (inj : Function.Injective d) (Q C E : Mat)
    (unit : E*E.transpose=1) (eig : C*E.transpose=E.transpose*diagonal d)
    (positive : ∀ i,0<dotProduct (E i) (Q.transpose i)) :
    E=anchoredRows d Q C := by
  have factor : C=BlockStress.conjugate E.transpose (diagonal d) := by
    unfold BlockStress.conjugate
    rw [transpose_transpose,←eig,Matrix.mul_assoc,mul_eq_one_comm.mp unit,mul_one]
  rw [factor]
  funext i
  exact (recover_on_hemisphere d inj E.transpose (by simpa using unit) i _ (by simpa using positive i)).symm

/-- Sufficiently far out, the signed rows depend only on the label and agree
exactly with decoding the uncapped Gram matrix of every physical witness there.
The common threshold works for all three directions and every axial label. -/
theorem signed_frame_physical_witnesses {d : V} {r : ℝ} {g : BasedFrame d} {s t : Generator 0}
    {q : V} {m : PhysicalMeridian t q g.point} {base : r<m.radius} (A : PhysicalScrewTail g s t m base)
    (pos : ∀ i,0<d i) (ss : s.spin≠0) (ts : t.spin≠0) (axis : t.rotation (t.field q)=0)
    {M : Mat} (F : ExteriorMaterialEigenframe d A.gramMap M) :
    ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 → ∀ (h : BasedFrame d),ExteriorWitness g s t m A.sectionMap u h →
      let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
      let E := anchoredRows d F.reference (A.gramMap u)
      E=anchoredRows d F.reference (physicalScrewGram h s δ) ∧ E*E.transpose=1 ∧ E.det=1 ∧
        physicalScrewGram h s δ*E.transpose=E.transpose*diagonal d ∧
        ∀ i,0<dotProduct (E i) (F.reference.transpose i) := by
  obtain ⟨B,cap⟩ := target_radius_from_source_cap (r:=r) g pos s t ss ts axis A.center m 1
  refine ⟨max (B+1) F.radius,fun u hu h witness => ?_⟩
  have far := (le_max_left (B+1) F.radius).trans hu
  have one : 1≤Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords) := by
    by_contra! small
    linarith [cap u h witness.1 witness.2.1 small.le]
  have obs := A.reads _ _ witness
  rw [max_eq_right one] at obs
  dsimp only
  rw [←obs]
  exact ⟨rfl,F.exactFrame u ((le_max_right _ _).trans hu)⟩

end
end Ericksen.Plane.CylinderModes
