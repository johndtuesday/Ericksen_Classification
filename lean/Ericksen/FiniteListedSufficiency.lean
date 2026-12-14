import Ericksen.Sufficiency
import Ericksen.FiniteSixPressures

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- A listed realization has the same physical mark, placement, and
inverse as the finite chart. Its smooth neighborhood may be smaller. -/
def finiteListedGerm (e : PartialHomeomorph V V) (x : V) : Prop :=
  ∃ c : Chart,c.base.coords=x ∧ placed c=(e : V→V) ∧ inverseCoord c=(e.symm : V→V) ∧ listed c

/-- A listed realization gives universal equilibrium on the finite
placement for every admissible C³ energy on its own open domain.
This direction uses neither interior analyticity nor a dimension bound. -/
theorem finite_universal_of_listed_germ {e : PartialHomeomorph V V} {x : V}
    (listed : finiteListedGerm e x) : finiteUniversal e x := by
  obtain ⟨c,b,f,g,h⟩:=listed
  have inc:=sufficiency_proved c h
  obtain ⟨B,E⟩:=chart_strain_transfer f g
  have mark : (c.place c.base).coords=e x := by change placed c c.base.coords=_;rw [f,b]
  constructor
  · obtain ⟨N,op,mem,sub,vol⟩:=inc.1
    rw [←b]
    filter_upwards [op.mem_nhds mem] with y hy
    have df : DifferentiableAt ℝ (placed c) y :=
      (c.smooth.contDiffAt (c.openSource.mem_nhds (sub hy))).differentiableAt (by decide)
    rw [←f,chartJac_eq df]
    exact vol y hy
  · intro Ω W op val sw
    obtain ⟨p,N,on,m,_,eq⟩:=inc.2 Ω W op (by rwa [B,mark]) sw
    refine ⟨p,?_⟩
    rw [← E,←mark]
    exact Filter.mem_of_superset (on.mem_nhds m) fun y hy=>(eq y hy).2

end
end Ericksen.Variable
