import Ericksen.CartesianWordProjections
import Ericksen.PlaneMetricJets

namespace Ericksen.Plane.CylinderModes
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Compatibility Matrix
open scoped ContDiff

/-- Relabel the physical Cartesian input directions by a linear parameter map. -/
def relabelInputs (σ : Fin 3 → Fin 3) := Cartesian.linear (transpose (fun a => basisVector (σ a) : Mat))

/-- The parameter map sends each standard input to its specified physical input. -/
theorem relabel_basis (σ : Fin 3 → Fin 3) (a : Fin 3) : relabelInputs σ (basisVector a)=basisVector (σ a) := by
  let D : Mat := fun a => basisVector (σ a)
  change Cartesian.linear D.transpose (basisVector a)=D a
  ext k; simp [Cartesian.linear_apply,mulVec,dotProduct,basisVector]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relabelling a source parameter transports a first partial throughout a germ. -/
theorem relabel_partial (σ : Fin 3 → Fin 3) {F : V → E} {z : V}
    (near : ∀ᶠ y in 𝓝 (relabelInputs σ z),ContDiffAt ℝ ∞ F y) (i : Fin 3) :
    pd i (F ∘ relabelInputs σ) =ᶠ[𝓝 z] pd (σ i) F ∘ relabelInputs σ := by
  let L := relabelInputs σ
  filter_upwards [L.continuous.continuousAt.tendsto.eventually near] with y hy
  unfold pd; rw [fderiv_comp _ (hy.differentiableAt (by simp)) L.differentiableAt,L.fderiv,
    ContinuousLinearMap.comp_apply,relabel_basis]; rfl

/-- Relabelling transports an ordered pair of partials, including repeated directions. -/
theorem relabel_second (σ : Fin 3 → Fin 3) {F : V → E} {z : V}
    (near : ∀ᶠ y in 𝓝 (relabelInputs σ z),ContDiffAt ℝ ∞ F y) (i j : Fin 3) :
    pd i (pd j (F ∘ relabelInputs σ)) z=pd (σ i) (pd (σ j) F) (relabelInputs σ z) :=
  (pd_congr (relabel_partial σ near j) i).trans
    ((relabel_partial σ (near.mono fun _ h => pd_smooth h (σ j)) i).self_of_nhds)

/-- The coordinate Gram of a smooth placement is smooth in every pair of slots. -/
theorem coordinate_gram_smooth {F : V → V} {x : V} (s : ContDiffAt ℝ ∞ F x) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (metricEntry F i j) x := by
  change ContDiffAt ℝ ∞ (fun y => ∑ n,pd i F y n*pd j F y n) x
  exact ContDiffAt.sum fun n _ => (contDiffAt_pi.mp (pd_smooth s i) n).mul (contDiffAt_pi.mp (pd_smooth s j) n)

/-- The Euclidean second-order Gram identity holds in the angular–axial
plane of the based material ruler, without requiring a diagonal Gram. -/
theorem angular_axial_metric_second {F : V → V} (near : ∀ᶠ x in 𝓝 (0:V),ContDiffAt ℝ ∞ F x) :
    pd 1 (pd 1 (metricEntry F 2 2)) 0+pd 2 (pd 2 (metricEntry F 1 1)) 0-
      2*pd 1 (pd 2 (metricEntry F 1 2)) 0=
    2*(dot (pd 1 (pd 2 F) 0) (pd 1 (pd 2 F) 0)-dot (pd 1 (pd 1 F) 0) (pd 2 (pd 2 F) 0)) := by
  let σ : Fin 3 → Fin 3 := ![1,2,0]
  let L := relabelInputs σ
  have mark : L 0=0 := map_zero L
  have reg : ∀ᶠ y in 𝓝 (L 0),ContDiffAt ℝ ∞ F y := mark.symm ▸ near
  have sm : ∀ᶠ y in 𝓝 (0:V),ContDiffAt ℝ ∞ (F ∘ L) y := (L.continuous.continuousAt.tendsto.eventually reg).mono
    fun y hy => hy.comp y L.contDiff.contDiffAt
  have gram (a b : Fin 3) : metricEntry (F ∘ L) a b =ᶠ[𝓝 (0:V)] metricEntry F (σ a) (σ b) ∘ L := by
    filter_upwards [relabel_partial σ reg a,relabel_partial σ reg b] with y ha hb
    change dot (pd a (F ∘ L) y) (pd b (F ∘ L) y)=_
    rw [ha,hb]; rfl
  have second (a b i j : Fin 3) : pd i (pd j (metricEntry (F ∘ L) a b)) 0=
      pd (σ i) (pd (σ j) (metricEntry F (σ a) (σ b))) 0 := by
    have eq := (gram a b).eventuallyEq_nhds.mono fun y hy => pd_congr hy j
    exact (pd_congr eq i).trans ((relabel_second σ (reg.mono fun _ h => coordinate_gram_smooth h (σ a) (σ b)) i j).trans (by rw [mark]))
  have vel (i j : Fin 3) : pd i (pd j (F ∘ L)) 0=pd (σ i) (pd (σ j) F) 0 :=
    (relabel_second σ reg i j).trans (by rw [mark])
  have law := plane_metric_second sm
  rw [second,second,second,vel,vel,vel] at law; exact law

end
end Ericksen.Plane.CylinderModes
