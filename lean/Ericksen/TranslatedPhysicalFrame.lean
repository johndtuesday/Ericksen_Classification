import Ericksen.FiniteRotationBand
import Ericksen.ExteriorTargetBound

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian Compatibility Matrix ScrewExterior

/-- Read a placement after moving the two Cartesian origins independently. -/
def shiftPlacement (a b : V) (F : V → V) (x : V) := F (x+a)-b

/-- Shifting either Cartesian origin preserves the full placement derivative. -/
theorem shift_placement_derivative (a b : V) (F : V → V) (x : V) :
    fderiv ℝ (shiftPlacement a b F) x=fderiv ℝ F (x+a) := by
  unfold shiftPlacement; rw [fderiv_sub_const,fderiv_comp_add_right]

/-- Translate both chart domains, both configurations, and their marked points. -/
def shiftChart (c : Chart) (a b : V) : Chart where
  source := (fun x => x+a) ⁻¹' c.source
  target := (fun y => y+b) ⁻¹' c.target
  openSource := c.openSource.preimage ((continuous_id.add (continuous_const (y:=a))))
  openTarget := c.openTarget.preimage ((continuous_id.add (continuous_const (y:=b))))
  base := ⟨c.base.coords-a⟩
  hasBase := by simpa using c.hasBase
  place := fun x => ⟨shiftPlacement a b (placed c) x.coords⟩
  inverse := fun y => ⟨shiftPlacement b a (inverseCoord c) y.coords⟩
  mapsTo := by intro x hx; change placed c (x+a)-b+b∈c.target; rw [sub_add_cancel]; exact c.mapsTo _ hx
  inverseMapsTo := by intro y hy; change inverseCoord c (y+b)-a+a∈c.source; rw [sub_add_cancel]; exact c.inverseMapsTo _ hy
  leftInv := by intro x hx; apply congrArg Material.mk
                change inverseCoord c (placed c (x+a)-b+b)-a=x
                rw [sub_add_cancel,show inverseCoord c (placed c (x+a))=x+a from congrArg Material.coords (c.leftInv _ hx),add_sub_cancel_right]
  rightInv := by intro y hy; apply congrArg Current.mk
                 change placed c (inverseCoord c (y+b)-a+a)-b=y
                 rw [sub_add_cancel,show placed c (inverseCoord c (y+b))=y+b from congrArg Current.coords (c.rightInv _ hy),add_sub_cancel_right]
  smooth := (c.smooth.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)).sub contDiffOn_const
  smoothInverse := (c.smoothInverse.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)).sub contDiffOn_const
  oriented := by
    intro x hx
    have e : gradient (fun X => ⟨shiftPlacement a b (placed c) X.coords⟩) x=gradient c.place (x+a) := by
      ext i j; exact congrFun (DFunLike.congr_fun (shift_placement_derivative a b _ x) _) i
    rw [e]; exact c.oriented _ hx

/-- Spatial strain at a translated Cartesian point is the original tensor. -/
theorem shift_spatial_tensor (c : Chart) (a b y : V) : spatialB (shiftChart c a b) y=spatialB c (y+b) := by
  have grad (x : V) : gradient (shiftChart c a b).place x=gradient c.place (x+a) := by
    ext i j; exact congrFun (DFunLike.congr_fun (shift_placement_derivative a b _ x) _) i
  unfold spatialB
  rw [grad,show ((shiftChart c a b).inverse ⟨y⟩).coords+a=inverseCoord c (y+b) from sub_add_cancel ..]
  rfl

/-- The two translated origins preserve incompressible universality with
the original trial energies and their individual local pressures. -/
theorem shift_chart_incompressible (c : Chart) (inc : incompressible c) (a b : V) :
    incompressible (shiftChart c a b) := by
  let h := shiftChart c a b
  have im : (h.place h.base).coords+b=(c.place c.base).coords := by
    change placed c (c.base.coords-a+a)-b+b=_; simp [placed]
  obtain ⟨U,op,base,sub,vol⟩ := inc.1
  refine ⟨⟨(fun x => x+a) ⁻¹' U,op.preimage ((continuous_id.add (continuous_const (y:=a)))),by simpa [h,shiftChart] using base,
    fun _ hh => sub hh,?_⟩,?_⟩
  · intro x hx
    have grad : gradient h.place x=gradient c.place (x+a) := by
      ext i j; exact congrFun (DFunLike.congr_fun (shift_placement_derivative a b _ x) _) i
    change (gradient h.place x).det=1; rw [grad]; exact vol _ hx
  · intro Ω W op ok reg
    rw [shift_spatial_tensor,im] at ok
    obtain ⟨p,U,uo,ub,us,eq⟩ := inc.2 Ω W op ok reg
    refine ⟨fun z => p (z+b),(fun z => z+b) ⁻¹' U,uo.preimage ((continuous_id.add (continuous_const (y:=b)))),
      by change (h.place h.base).coords+b∈U; rwa [im],fun _ hh => us hh,?_⟩
    intro y hy
    obtain ⟨en,dp,bal⟩ := eq _ hy
    refine ⟨(shift_spatial_tensor c a b y).symm ▸ en,(differentiableAt_comp_add_right b).mpr dp,?_⟩
    intro i; rw [fderiv_comp_add_right,←bal i]
    unfold divergence
    apply Finset.sum_congr rfl; intro j _
    have eqf : (fun q => elastic h W q i j)=(fun q => elastic c W (q+b) i j) := by
      funext q; simp only [elastic,h,shift_spatial_tensor]
    rw [eqf,fderiv_comp_add_right (f:=fun z : V => elastic c W z i j) b]

/-- A translated actual signed frame, with all energies and its spectrum preserved. -/
def shiftedFrame {d : V} (f : BasedFrame d) (a b : V) : BasedFrame d where
  chart := shiftChart f.chart a b
  inc := shift_chart_incompressible _ f.inc a b
  axes := fun y => f.axes (y+b)
  frame := by
    let h := shiftChart f.chart a b
    have mark : (h.place h.base).coords+b=f.point := by
      change placed f.chart (f.chart.base.coords-a+a)-b+b=_; simp [BasedFrame.point,placed]
    have lim := ((continuous_id.add (continuous_const (y:=b)))).tendsto' _ _ mark
    filter_upwards [lim.eventually f.frame] with y hy
    exact ⟨hy.1,hy.2.1,(shift_spatial_tensor _ _ _ _).trans hy.2.2.1,
      fun i j => (hy.2.2.2 i j).comp y (contDiff_id.add contDiff_const).contDiffAt⟩

end
end Ericksen.Plane.CylinderModes
