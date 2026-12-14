import Ericksen.NetCubicCompatibility
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- Equality of the two calculated derivatives forces the actual
compatibility cubic, independently of any algebraic cone or slice. -/
theorem net_cubic_from_equal_derivatives {B : Vec 6} {Z : V} {m v : ℝ}
    (left : v=m) (right : v=m-2*netCubic B Z) : netCubic B Z=0 := by linarith only [left,right]

/-- In every physical normalized principal chart, the unscaled six bends
and three auxiliary derivatives satisfy the cubic. The spectrum may be
in any order; the seven required first-order formulas are ratio independent. -/
theorem physical_net_cubic {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) :
    let e:=netFrameField L
    let B:=fun k t=>netBends L t k
    ∀ᶠ y in 𝓝 F.base.coords,netCubic (netBends L y) (netAuxiliary e B y)=0 := by
  intro e B
  have table:=physical_net_first_order pos inj net
  filter_upwards [eventually_eventually_nhds.mpr table,net.2.2.2] with y tab ny
  have se (i : Fin 3) : ContDiffAt ℝ ∞ (e i) y:=(ny.1 i).neg.exp.smul contDiffAt_const
  have br01 : bracket (e 0) (e 1) y=B 4 y • e 0 y+B 5 y • e 1 y := by
    rw [net_frame_bracket ny.1];change _= _+(-netD L 0 (L 1) y) • _;rw [neg_smul,sub_eq_add_neg];rfl
  have br12 : bracket (e 1) (e 2) y=B 0 y • e 1 y+B 1 y • e 2 y := by
    rw [net_frame_bracket ny.1];change _= _+(-netD L 1 (L 2) y) • _;rw [neg_smul,sub_eq_add_neg];rfl
  obtain ⟨one,two⟩:=net_cubic_mixed_derivatives (B:=B) se (net_bends_smooth ny.1)
    (tab.mono fun t h i k slot=>(h i k).trans (net_cubic_slot_agreement _ _ _ slot)) br01 br12
  exact net_cubic_from_equal_derivatives one two

/-- Formula (F.2) for the actual ordered, rescaled state of the physical
net. Both commutator evaluations of E₂c hold on the same neighborhood. -/
theorem physical_normalized_cubic {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let A:=Real.sqrt ρ
    let C:=Real.sqrt (ρ+1)
    let e:=normalizedNetField L A C
    let B:=normalizedNetBends L A C
    let Z:=netAuxiliary e B
    ∀ᶠ y in 𝓝 F.base.coords,netCubic (fun k=>B k y) (Z y)=0 ∧
      along (e 1) (fun t=>Z t 2) y=Z y 1*(B 3 y+B 5 y)+2*B 1 y*Z y 2 := by
  intro ρ A C e B Z
  have table:=physical_normalized_evolution pos inj net ord
  filter_upwards [eventually_eventually_nhds.mpr table,net.2.2.2] with y tab ny
  have se (i : Fin 3) : ContDiffAt ℝ ∞ (e i) y:=
    contDiffAt_const.smul ((ny.1 i).neg.exp.smul contDiffAt_const)
  have sb (k : Fin 6) : ContDiffAt ℝ ∞ (B k) y:=(net_bends_smooth ny.1 k).div_const _
  obtain ⟨br01,br12,_⟩:=normalized_net_brackets ny.1 A C
  obtain ⟨one,two⟩:=net_cubic_mixed_derivatives se sb (tab.mono fun t h i k _=>h i k) br01 br12
  exact ⟨net_cubic_from_equal_derivatives one two,one⟩

/-- The actual nine variables of §F.2.1: six normalized bend readings
followed by the three measured derivatives a,b,c. -/
def netNineState (e : Fin 3 → V → V) (B : Fin 6 → V → ℝ) (y : V) : Vec 9 :=
  Fin.append (fun k=>B k y) (netAuxiliary e B y)
end
end Ericksen.OneTwist
