import Ericksen.LocalParallelFrame
import Ericksen.CommutingFrameCoordinates
import Ericksen.RulingAffineGerm
import Ericksen.PlaneCoframe

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Frame Ericksen.Plane Ericksen.OneTwist
open scoped ContDiff
noncomputable section

/-- Metric compatibility in the parallel equation convention D W = A W. -/
def parallelMetricAt (A : V→ParallelCoefficient) (g : V→V→L[ℝ](V→L[ℝ]ℝ)) (y : V) : Prop :=
  ∀ h u v,fderiv ℝ g y h u v+g y (A y h u) v+g y u (A y h v)=0

/-- Pairing two parallel sections with a compatible ruler gives a constant scalar on a neighborhood. -/
theorem parallel_metric_pair_constant {A : V→ParallelCoefficient} {g : V→V→L[ℝ](V→L[ℝ]ℝ)} {U W : V→V} {z : V}
    (dg : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ g y ∧ parallelMetricAt A g y)
    (du : ∀ᶠ y in 𝓝 z,HasFDerivAt U ((A y).flip (U y)) y)
    (dw : ∀ᶠ y in 𝓝 z,HasFDerivAt W ((A y).flip (W y)) y) :
    ∀ᶠ y in 𝓝 z,g y (U y) (W y)=g z (U z) (W z) := by
  apply Ericksen.Repeated.ruling_zero_derivative_constant (f:=fun y=>g y (U y) (W y))
  filter_upwards [dg,du,dw] with y gd ud wd
  apply ((gd.1.hasFDerivAt.clm_apply ud).clm_apply wd).congr_fderiv
  ext1 h
  change g y (U y) (A y h (W y))+(g y (A y h (U y)) (W y)+fderiv ℝ g y h (U y) (W y))=0
  linarith only [gd.2 h (U y) (W y)]

/-- The Cartesian bilinear ruler obtained by measuring the images under a linear map. -/
def developedRuler (D : V→L[ℝ]V) : V→L[ℝ](V→L[ℝ]ℝ) :=
  ((ContinuousLinearMap.compL ℝ V V ℝ).flip D).comp (lower.comp D)

/-- The developed ruler is exactly the Euclidean scalar product of the two images. -/
theorem developed_ruler_apply (D : V→L[ℝ]V) (u v : V) : developedRuler D u v=dot (D u) (D v) := by
  change lower (D u) (D v)=_;rw [lower_apply,axisForm_apply]

/-- A smooth flat torsion-free compatible connection develops the given ruler.
Only the orthonormal basis at one point is specified. All parallel fields,
potentials, and the coordinate inverse are constructed locally. -/
theorem parallel_development_witness {A : V→ParallelCoefficient} {g : V→V→L[ℝ](V→L[ℝ]ℝ)} {z : V}
    (s : ContDiffAt ℝ ∞ A z) (flat : ∀ᶠ y in 𝓝 z,parallelSystemFlatAt A y)
    (tors : ∀ᶠ y in 𝓝 z,∀ u v,A y u v=A y v u)
    (metric : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ g y ∧ parallelMetricAt A g y)
    {b : Fin 3→V} (basis : (Matrix.of (fun i j=>b j i) : Mat).det≠0)
    (orth : ∀ i j,g z (b i) (b j)=dot (basisVector i) (basisVector j)) :
    ∃ (E : Fin 3→V→V) (e : PartialHomeomorph V V),z∈e.source ∧ e z=0 ∧ ContDiffAt ℝ ∞ (e : V→V) z ∧
      ContDiffAt ℝ ∞ (e.symm : V→V) 0 ∧
      (∀ᶠ y in 𝓝 z,(movingFrameMatrix E y).det≠0 ∧ ∀ i,HasFDerivAt (E i) ((A y).flip (E i y)) y) ∧
      (∀ᶠ y in 𝓝 z,∀ i,fderiv ℝ (e : V→V) y (E i y)=basisVector i) ∧
      ∀ᶠ y in 𝓝 z,∀ u v,g y u v=dot (fderiv ℝ (e : V→V) y u) (fderiv ℝ (e : V→V) y v) := by
  obtain ⟨E,base,reg,law⟩:=local_flat_parallel_frame s flat b basis
  have comm : ∀ᶠ y in 𝓝 z,∀ i j,Ericksen.Compatibility.bracket (E i) (E j) y=0 := by
    filter_upwards [law,tors] with y h sym
    intro i j;unfold Ericksen.Compatibility.bracket;rw [(h.2 j).fderiv,(h.2 i).fderiv]
    exact sub_eq_zero.mpr (sym _ _)
  obtain ⟨e,mem,zero,se,si,read⟩:=commuting_frame_coordinates reg law.self_of_nhds.1 comm
  have pairs (i j : Fin 3) := parallel_metric_pair_constant metric
    (law.mono fun y h=>h.2 i) (law.mono fun y h=>h.2 j)
  refine ⟨E,e,mem,zero,se,si,law,read,?_⟩
  filter_upwards [law,read,eventually_all.mpr fun i=>eventually_all.mpr (pairs i)] with y h coord p
  let D:=fderiv ℝ (e : V→V) y
  have same : g y=developedRuler D := frame_reading_ext h.1 fun i=>frame_reading_ext h.1 fun j=>by
    rw [developed_ruler_apply,p i j,base,base,orth];exact congrArg₂ dot (coord i).symm (coord j).symm
  intro u v;rw [same,developed_ruler_apply]

/-- The centered Euclidean development obtained from a prescribed orthonormal basis. -/
theorem develop_from_parallel_basis {A : V→ParallelCoefficient} {g : V→V→L[ℝ](V→L[ℝ]ℝ)} {z : V}
    (s : ContDiffAt ℝ ∞ A z) (flat : ∀ᶠ y in 𝓝 z,parallelSystemFlatAt A y)
    (tors : ∀ᶠ y in 𝓝 z,∀ u v,A y u v=A y v u)
    (metric : ∀ᶠ y in 𝓝 z,DifferentiableAt ℝ g y ∧ parallelMetricAt A g y)
    {b : Fin 3→V} (basis : (Matrix.of (fun i j=>b j i) : Mat).det≠0)
    (orth : ∀ i j,g z (b i) (b j)=dot (basisVector i) (basisVector j)) :
    ∃ e : PartialHomeomorph V V,z∈e.source ∧ e z=0 ∧ ContDiffAt ℝ ∞ (e : V→V) z ∧
      ContDiffAt ℝ ∞ (e.symm : V→V) 0 ∧
      ∀ᶠ y in 𝓝 z,∀ u v,g y u v=dot (fderiv ℝ (e : V→V) y u) (fderiv ℝ (e : V→V) y v) := by
  obtain ⟨_,e,mem,zero,se,si,_,_,eq⟩:=parallel_development_witness s flat tors metric basis orth
  exact ⟨e,mem,zero,se,si,eq⟩

end
end Ericksen.Variable
