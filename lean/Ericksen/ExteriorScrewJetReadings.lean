import Ericksen.ExteriorScrewJetCompactness

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Matrix ScrewExterior
attribute [local instance] exteriorMatrixMetric

/-- Normalized Cartesian strain derivative at an actual material mark. The
triad is measured at the base and held fixed for all differentiations. -/
def physicalScrewWord {d : V} (h : BasedFrame d) (s : Generator 0) (δ : ℝ)
    (w : List (Fin 3)) (i j : Fin 3) : ℝ :=
  let D := screwBasis s (screwTangentialVelocity s h.chart.base.coords δ)
  δ^w.length*rulerWord D (fun y=>sourceGram h D y i j) w h.chart.base.coords

/-- Any Cartesian word determined on unit pure cylinders by their center tensor
has the same uniform limiting reading over all physical exterior representatives.
Either a sufficiently large source or target radius suffices. -/
theorem uniform_screw_word_of_cylinder_readback {d : V} {r : ℝ} {g : BasedFrame d} {s t : Generator 0}
    {q : V} {m : PhysicalMeridian t q g.point} {base : r<m.radius} (A : PhysicalScrewTail g s t m base)
    (pos : ∀ i,0<d i) (ss : s.spin≠0) (ts : t.spin≠0) (axis : t.rotation (t.field q)=0)
    (hr : 0≤r) (eligible : DimensionBound d ∨ forceSlope (placed g.chart) s g.chart.base.coords=0) {P : Mat}
    (uniform : ∀ ε : ℝ,0<ε → ∃ R : ℝ,∀ u : Domain r,R≤u.val 0 → dist (A.gramMap u) P<ε)
    (w : List (Fin 3)) (i j : Fin 3) (J : Mat → ℝ)
    (realized : ∀ b : RotationMark d,MarkedCylinder b.frame.chart →
      speedSq b.source b.frame.chart.base.coords=dot b.source.spin b.source.spin →
      physicalScrewWord b.frame b.source 1 w i j=J (physicalScrewGram b.frame b.source 1)) :
    ∀ ε : ℝ,0<ε → ∃ T S : ℝ,∀ u h,ExteriorWitness g s t m A.sectionMap u h →
      let δ := Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)
      T<u.val 0 ∨ S<δ → dist (physicalScrewWord h s δ w i j) (J P)<ε := by
  let val := fun (_ : Domain r) (h : BasedFrame d)=>
    physicalScrewWord h s (Real.sqrt (orbitRadiusSq s A.sourceCenter h.chart.base.coords)) w i j
  have compact (u : ℕ → Domain r) (h : ℕ → BasedFrame d)
      (mem : ∀ n,ExteriorWitness g s t m A.sectionMap (u n) (h n))
      (far : Tendsto (fun n=>(u n).val 0) atTop atTop) :
      ∃ φ : ℕ → ℕ,StrictMono φ ∧ Tendsto (fun n=>val (u (φ n)) (h (φ n))) atTop (𝓝 (J P)) := by
    let δ := fun n=>Real.sqrt (orbitRadiusSq s A.sourceCenter (h n).chart.base.coords)
    obtain ⟨esc,_,sq,pd⟩ := escaping_source_radii pos s t ss ts axis A.center m u h
      (fun n=>(mem n).1) (fun n=>(mem n).2.1) far
    obtain ⟨L⟩ := A.extract u h mem far
    have pinned := escaping_screw_mark_value A uniform u h mem far esc L
    let D := fun n=>screwBasis s (screwTangentialVelocity s (h n).chart.base.coords (δ n))
    have orth : ∀ᶠ n in atTop,gram (D (L.index n)) (fun _=>1) := by
      filter_upwards [L.subsequence.tendsto_atTop.eventually pd] with n pn
      exact (physical_screw_orthonormal s ss A.center pn (sq (L.index n)).symm).1
    have cyl : Nonempty (MarkedCylinder L.mark.frame.chart) := by
      rcases eligible with bound|zero
      · exact local_bounded_pure_rotation_cylinder L.mark bound
      · obtain ⟨_,c,_⟩ := local_zero_forward_rotation_diagonal L.mark (L.forwardSlope.trans zero)
        exact ⟨c⟩
    obtain ⟨c⟩ := cyl
    have speed : speedSq L.mark.source L.mark.frame.chart.base.coords=dot L.mark.source.spin L.mark.source.spin := by
      rw [L.sourceSpin];exact L.unitSpeed
    have read := realized L.mark c speed
    rw [pinned] at read
    simp only [physicalScrewWord,one_pow,one_mul] at read
    refine ⟨L.index,L.subsequence,?_⟩
    exact read ▸ screw_limit_strain_word_converges L A.positive esc D (screw_limit_directions_tendsto L esc) orth w i j
  intro ε ep
  obtain ⟨T,first⟩ := uniform_witnessed_exterior _ val (J P) compact ε ep
  let Q := fun u h=>dist (val u h) (J P)<ε
  have plus : ∃ T : ℝ,∀ u h,ExteriorWitness g s t m A.sectionMap u h → T<u.val 0 → Q u h :=
    ⟨T,fun u h mem high=>first u h mem high.le⟩
  obtain ⟨S,second⟩ := (uniform_screw_tail_iff hr g pos s t ss ts axis A.center m A.sectionMap Q).mp plus
  exact ⟨T,S,fun u h mem high=>high.elim (fun ht=>first u h mem ht.le) (second u h mem)⟩

end
end Ericksen.Plane.CylinderModes
