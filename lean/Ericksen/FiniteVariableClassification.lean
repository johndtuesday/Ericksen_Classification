import Ericksen.FiniteSixPressures

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Corollary B.19 at finite regularity on a connected material region.
The interior regularity implication is used at each point with its own
neo-Hookean pressure. The six pressures at the mark need no common
prescribed multiplier. The output chart has the original source region,
the original coordinate maps, and the original mark. -/
theorem finite_connected_variable_classification (interior : mixedInteriorRegularity)
    (e : PartialHomeomorph V V) {x a b : V} {U : Set V} (op : IsOpen U) (conn : IsPreconnected U)
    (hx : x∈U) (sub : U⊆e.source) (sf : ContDiffOn ℝ 3 (e : V→V) U)
    (volume : ∀ z∈U,(chartJac e z).det=1)
    (neo : ∀ z∈U,∃ p : V→ℝ,pressureBalances (finiteSpatialStrain e) p (e z))
    (tests : ∀ i : Fin 6,∃ p : V→ℝ,pressureBalances (strainElastic (finiteSpatialStrain e) (sixTrialEnergy i)) p (e x))
    (ha : a∈U) (hb : b∈U)
    (diff : tracePair (finiteSpatialStrain e (e a))≠tracePair (finiteSpatialStrain e (e b))) :
    ∃ (c : Chart) (f : Family), c.base.coords=x ∧ c.source=U ∧ c.target=e '' U ∧
      placed c=(e : V→V) ∧ inverseCoord c=(e.symm : V→V) ∧ regularVariableFamily f ∧ listedFamily c f := by
  have an : AnalyticOnNhd ℝ (e : V→V) U := by
    intro z hz
    obtain ⟨p,hp⟩:=neo z hz
    exact (finite_neo_hookean_analytic interior e (sub hz) (sf.contDiffAt (op.mem_nhds hz))
      (Filter.mem_of_superset (op.mem_nhds hz) volume) hp).1
  obtain ⟨c,base,src,tgt,F,G,iso⟩:=finite_analytic_chart e op hx sub an volume
  obtain ⟨B,E⟩:=chart_strain_transfer F G
  have six (i : Fin 6) : ∃ p,pressureBalances (elastic c (sixTrialEnergy i)) p (placed c c.base.coords) := by
    rw [E,F,base];exact tests i
  obtain ⟨f,h⟩:=six_tests_connected_variable_classification iso six op conn (base ▸ hx) (src ▸ Subset.rfl)
    (F ▸ an) ha hb (by rwa [F,B])
  exact ⟨c,f,base,src,tgt,F,G,h⟩

/-- Universal equilibrium pointwise on the connected region supplies
all the local pressures and the volume hypotheses for the finite B.19
return. In particular the two distinct readings may be remote from the mark. -/
theorem finite_universal_variable_classification (interior : mixedInteriorRegularity)
    (e : PartialHomeomorph V V) {x a b : V} {U : Set V} (op : IsOpen U) (conn : IsPreconnected U)
    (hx : x∈U) (sub : U⊆e.source) (sf : ContDiffOn ℝ 3 (e : V→V) U)
    (univ : ∀ z∈U,finiteUniversal e z) (ha : a∈U) (hb : b∈U)
    (diff : tracePair (finiteSpatialStrain e (e a))≠tracePair (finiteSpatialStrain e (e b))) :
    ∃ (c : Chart) (f : Family),c.base.coords=x ∧ c.source=U ∧ c.target=e '' U ∧
      placed c=(e : V→V) ∧ inverseCoord c=(e.symm : V→V) ∧ regularVariableFamily f ∧ listedFamily c f :=
  finite_connected_variable_classification interior e op conn hx sub sf (fun z hz=>(univ z hz).1.self_of_nhds)
    (fun z hz=>finite_first_pressure (sub hz) (sf.contDiffAt (op.mem_nhds hz)) (finite_universal_gives_six (univ z hz)))
    (finite_universal_gives_six (univ x hx)).2 ha hb diff

end
end Ericksen.Variable
