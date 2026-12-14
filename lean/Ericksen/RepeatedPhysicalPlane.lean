import Ericksen.RepeatedPlaneContinuation
import Ericksen.RepeatedPlanarSpacing
import Ericksen.RepeatedSpectralDyad

namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase
noncomputable section

/-- The rank-zero leaf conclusion supplies the physical repeated strain
eigenvector on a seed even if the pointwise eigenframe changes sign. -/
theorem planar_seed_eigenvector {A : V → Mat} {z : V} {I : Set ℝ} {n : ℝ → V}
    {m s : ℝ} (distinct : m ≠ s)
    (axes : ∃ e : V, dot e e = 1 ∧ ∀ u ∈ I, dot e (n u) = 0)
    (spectrum : ∀ᶠ y in 𝓝 z, ∃ u ∈ I, ∃ U : Mat,U.transpose*U=1 ∧
      A y=BlockStress.conjugate U (diagonal ![m,m,s]) ∧
      ((fun i => U i 2)=n u ∨ (fun i => U i 2)= -n u)) :
    ∃ e : V,dot e e=1 ∧ ∀ᶠ y in 𝓝 z,(A y).mulVec e=m • e := by
  obtain ⟨e,unit,perp⟩:=axes
  refine ⟨e,unit,?_⟩
  filter_upwards [spectrum] with y ⟨u,hu,U,orth,hA,sign⟩
  rw [hA,repeated_plane_iff_perpendicular distinct orth]
  have zero : dotProduct (n u) e = 0 := (dotProduct_comm _ _).trans (perp u hu)
  rcases sign with h|h <;> rw [h]
  · exact zero
  · change dotProduct (-(n u)) e=0
    simp [neg_dotProduct,zero]

/-- At an arbitrary base, a planar seed in an analytic spatial strain chart
suffices for the current-development conclusion of Proposition C.5. The lapse
law and leaf paths are supplied only on that seed's interval of normals. -/
theorem planar_patch_physical_return (c : Chart) {U : Set V} {z : V} {m s : ℝ}
    (distinct : m≠s) (sub : U ⊆ c.target) (connected : IsPreconnected U)
    (base : U ∈ 𝓝 (c.place c.base).coords) (seed : z ∈ U)
    (forward : ∀ y ∈ U, AnalyticAt ℝ (placed c) (inverseCoord c y))
    {n v acc x₀ : ℝ → V} {P offset dc ddc : ℝ → ℝ} {I : Set ℝ} {a : ℝ}
    (interval : OrdConnected I) (op : IsOpen I) (mark : a ∈ I)
    (rp : ContinuousOn P I) (ra : ContinuousOn acc I)
    (unit : ∀ t ∈ I,dot (n t) (n t)=1)
    (jets : ∀ t ∈ I,HasDerivAt n (v t) t ∧ HasDerivAt v (acc t) t ∧
      HasDerivAt offset (dc t) t ∧ HasDerivAt dc (ddc t) t)
    (paths : ∀ t ∈ I,∀ᶠ y in 𝓝 (x₀ t),dot (n t) y=dot (n t) (x₀ t) →
      ∃ (x : ℝ → V) (L : ℝ → ℝ), x t=y ∧ HasDerivAt L (P t*L t) t ∧
      ∀ᶠ u in 𝓝 t, HasDerivAt x (L u • n u) u ∧ dot (n u) (x u)=offset u)
    (spectrum : ∀ᶠ y in 𝓝 z, ∃ u ∈ I, ∃ R : Mat,R.transpose*R=1 ∧
      spatialB c y=BlockStress.conjugate R (diagonal ![m,m,s]) ∧
      ((fun i => R i 2)=n u ∨ (fun i => R i 2)= -n u)) :
    ∃ e : V, dot e e=1 ∧ ∀ᶠ y in 𝓝 (c.place c.base).coords, (spatialB c y).mulVec e=m • e := by
  have axes:=planar_chart_has_fixed_axis interval op mark rp ra unit jets paths
  obtain ⟨e,length,germ⟩:=planar_seed_eigenvector distinct axes spectrum
  apply current_repeated_plane_at_base c distinct sub connected base seed forward
  exact ⟨e,length,germ.mono fun y h=>(projector_kernel_iff m s distinct _ _).mpr h⟩

end
end Ericksen.Repeated
