import Ericksen.AnalyticInvariantGerm
import Ericksen.SimpleSpectrumExtraction
import Ericksen.DoubleSpectrumExtraction

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- At every current point of the regular six-test ball, the original
physical data yield the complete Appendix B spectral patch on the rebased
chart. The discriminant chooses the simple or double construction. -/
theorem spectral_patch_at_regular_point {c : Chart} {o : V} {r : ℝ} (ball : regularSixTestBall c o r)
    {z : V} (hz : z∈Metric.ball o r) :
    regularVariableSpectralPatch (c.rebase (inverseCoord c z) (c.inverseMapsTo z (ball.2.1 hz))) := by
  obtain ⟨j,profiles⟩:=six_test_joint_force_profiles ball
  have tgt:=ball.2.1 hz
  have vol : ∀ᶠ y in 𝓝 z,(spatialB c y).det=1 :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) fun _ h=>ball.2.2.1 _ h
  rcases ball.2.2.2.2.2 with double|simple
  · apply extract_double_normal_spectrum tgt (profiles z hz)
    obtain ⟨i,regular⟩:=ball.2.2.2.2.1
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
    exact ⟨ball.2.2.1 y hy,double y hy,i,(regular y hy).2⟩
  obtain ⟨d,P,p,q,patch,ruler,mult⟩:=extract_distinct_normal_spectrum tgt (profiles z hz) vol (simple z hz)
  let c':=c.rebase (inverseCoord c z) (c.inverseMapsTo z tgt)
  have at0 : placed c' c'.base.coords=z := congrArg Current.coords (c.rightInv z tgt)
  change regularVariableSpectralPatch c'
  unfold regularVariableSpectralPatch
  rw [at0]
  exact Or.inl ⟨_,d,P,p,q,patch,ruler,Or.inl mult⟩

/-- Discharge the six-pressure spectral extraction formerly needed as an
input to B.19. The center of the selected regular ball itself suffices. -/
theorem six_test_spectral_extraction : sixTestSpectralExtraction := by
  intro c z r ball
  have mem : z∈Metric.ball z r := Metric.mem_ball_self ball.1
  exact ⟨z,c.inverseMapsTo z (ball.2.1 mem),mem,spectral_patch_at_regular_point ball mem⟩

/-- At every point of a regular six-test ball the physical chart belongs
locally to an affine or classical F1–F4 family. Repeated normal data are
excluded by the measured B.16 contradiction. -/
theorem six_test_regular_classification {c : Chart} {o : V} {r : ℝ} (ball : regularSixTestBall c o r)
    {z : V} (hz : z∈Metric.ball o r) :
    let c':=c.rebase (inverseCoord c z) (c.inverseMapsTo z (ball.2.1 hz))
    (∃ f : Family,regularVariableFamily f ∧ listedFamily c' f) ∧ incompressible c' := by
  have iso:=rebase_volume_from_spatial (ball.2.1 hz) (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz)
    fun y h=>ball.2.2.1 y h)
  exact regular_variable_physical_return iso (spectral_patch_at_regular_point ball hz)

end
end Ericksen.Variable
