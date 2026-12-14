import Ericksen.CoherentSimilarityAtlas
import Ericksen.UnwrappedTubeLabels
import Ericksen.PhysicalAtlasPressure

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- A chart on every log-cylinder label in the fixed spin-adapted source ruler.
Neighboring placements agree as ambient germs at their common physical mark.
Each chart retains the exact forward placement produced by its shell representative. -/
structure DevelopedPolarFamily (d : V) (c : MaterialCircleBand) (q : V) (U : Mat) (spinRate : ℝ)
    (S : C(shellStrip,AmbientGerm (id : V→V))) where
  frame : V→BasedFrame d
  mark : ∀ x,(frame x).chart.base.coords=tubeLogPosition x
  coherent : ∀ x,∀ᶠ y in 𝓝 x,placed (frame y).chart =ᶠ[𝓝 (tubeLogPosition y)] placed (frame x).chart
  shell : ∀ x,∃ f : BasedFrame d,f.chart.base.coords=materialShellMark c.sourceCenter U 1 (tubeShellLabel spinRate x) ∧
    S (tubeShellLabel spinRate x)∈graph (placed f.chart) univ ∧
    placed (frame x).chart=(polarTransport c.material c.spatial q (tubeLogPolar x 1) (placed f.chart)) ∘ U.mulVec

/-- Construct the coherent family from the continuous shell section. Each chart uses
the actual similarity time at its height and physical radius. Local equivariance
proves coherence in neighborhoods with both varying time and varying longitude. -/
theorem developed_polar_family {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (q : V) (sc : c.sourceCenter=0) (cd : c.spatial.field q=0)
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1) (spinRate : ℝ)
    (spin : c.material.spin=spinRate • U.mulVec (basisVector 2)) (S : C(shellStrip,AmbientGerm (id : V→V)))
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z)) :
    Nonempty (DevelopedPolarFamily d c q U spinRate S) := by
  obtain ⟨cl,position⟩:=tube_shell_parametrization c sc U ort det spinRate spin
  obtain ⟨h,hh,agree⟩:=coherent_polar_transport pos inj c q sc cd U S phys (tubeShellLabel spinRate)
    (fun x=>tubeLogPolar x 1) cl ((continuous_apply 1).comp tube_log_polar_data.1)
  let B : SourcePose:=⟨U,ort,det,0⟩
  have back (x : V) : B.act (tubeLogPosition x)=(h x).chart.base.coords:=by
    exact (by simp [B,SourcePose.act] : B.act (tubeLogPosition x)=U.mulVec (tubeLogPosition x)).trans ((position x).symm.trans (hh x).1.symm)
  choose g posed using fun x=>based_source_pose (h x) B (tubeLogPosition x) (back x)
  have mark (x : V) : (g x).chart.base.coords=tubeLogPosition x:=by rw [posed];rfl
  have place (x : V) : placed (g x).chart=placed (h x).chart ∘ U.mulVec:=by
    rw [posed];funext y;change placed (h x).chart (U.mulVec y+0)=_;rw [add_zero];rfl
  refine ⟨⟨g,mark,?_,?_⟩⟩
  · intro x
    filter_upwards [agree x] with y hy
    rw [position y] at hy
    rw [place,place]
    exact hy.comp_tendsto (Cartesian.linear U).continuous.continuousAt.tendsto
  · intro x
    obtain ⟨f,mk,gr,eq⟩:=(hh x).2
    exact ⟨f,mk,gr,by rw [place,eq]⟩

/-- Each physical projector of the developed family has a single pressure on the
entire unrestricted angular cover. Its anchored value and every pullback derivative
are determined without any period or endpoint matching hypothesis. -/
theorem developed_polar_pressure {d c q U spinRate S} (g : DevelopedPolarFamily d c q U spinRate S)
    (i : Fin 3) (o : V) :
    ∃ P : V→ℝ,P o=0 ∧ ∀ x,HasFDerivAt P
      ((forceForm (materialProjectorStress d (placed (g.frame x).chart) i) (tubeLogPosition x)).comp
        (fderiv ℝ tubeLogPosition x)) x :=
  physical_atlas_pressure tubeLogPosition tube_log_position_smooth g.frame g.mark g.coherent i o

end
end Ericksen.Plane.Dilation
