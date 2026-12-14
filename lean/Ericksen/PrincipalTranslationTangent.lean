import Ericksen.NonprincipalTranslation

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame

/-- The spatial strain has the matched translation as an eigenvector, with
the eigenvalue read directly from the two translation speeds. -/
theorem spatial_translation_eigen (c : Chart) {x u v : V} (hx : x∈c.source) (nu : u≠0)
    (push : fderiv ℝ (placed c) x u=v) (principal : principalSource c x u) :
    (spatialB c (placed c x)).mulVec v=(dot v v/dot u u) • v := by
  let J := jac (placed c) x
  have q : J.mulVec u=v := (mat_action _ _ _).trans push
  have back : inverseCoord c (placed c x)=x := congrArg Material.coords (c.leftInv _ hx)
  have B : spatialB c (placed c x)=J*J.transpose := by
    change gradient c.place (inverseCoord c (placed c x)) * (gradient c.place (inverseCoord c (placed c x))).transpose=_; rw [back]; rfl
  obtain ⟨m,h⟩ := principal
  have action (w : V) : dotProduct (J.mulVec u) (J.mulVec w)=m*dot u w := h w
  have mass : dot u u≠0 := fun eq => nu (dotProduct_self_eq_zero.mp eq)
  have test := action u; rw [q] at test
  have ratio : dot v v/dot u u=m := (div_eq_iff mass).2 test
  have tv : J.transpose.mulVec v=m • u := by
    funext i
    have e := action (basisVector i)
    rw [q,dotProduct_mulVec,← mulVec_transpose] at e
    simpa [dot,dotProduct,basisVector] using e
  rw [B,ratio,← mulVec_mulVec,tv,mulVec_smul,q]

/-- The same nonzero spatial direction is principal at every point of the
analytic blow-up box, with one fixed eigenvalue for the entire box. -/
theorem tangent_box_principal {d box g s t} (q : AnalyticTranslationTangent (d := d) box g s t)
    (positive : ∀ i,0<d i) (distinct : Function.Injective d) (nz : ∀ n,brackets (g n).state≠0) :
    ∀ y∈box.domain,(stateStrain d (rayEndpoint box.flow q.base y)).mulVec q.v=
      (dot q.v q.v/dot q.u q.u) • q.v := by
  intro y hy
  obtain ⟨a⟩ := q.physical_chart positive distinct nz hy
  let c := a.frame.chart; let x := c.base.coords
  have h := (tangent_principal_germ a q.material_nonzero).self_of_nhds
  have e := spatial_translation_eigen c c.hasBase q.material_nonzero (a.forward_translation x c.hasBase) h
  change (spatialB a.frame.chart (a.frame.chart.place a.frame.chart.base).coords).mulVec q.v=_ at e
  rw [a.strain _ (a.frame.chart.mapsTo _ a.frame.chart.hasBase),a.marked] at e
  exact e

end
end Ericksen.OrbitPair
