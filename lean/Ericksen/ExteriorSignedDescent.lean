import Ericksen.ExteriorSignedAgreement

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility AmbientGerm

/-- Each physical inverse and its signed axes realize one spectral germ at all
sufficiently close marks in the full three-dimensional target. -/
theorem nearby_inverse_spectral {d : V} (h : BasedFrame d) :
    ∀ᶠ y in 𝓝 h.point,spectralGerm d (inverseStrain (inverseCoord h.chart)) h.axes y := by
  apply eventually_eventually_nhds.mpr
  filter_upwards [inverse_strain_germ h.chart h.inc.1,h.frame] with y hB hy
  exact ⟨hy.2.1,hB.2.trans hy.2.2.1,hy.2.2.2⟩

/-- A locally realized choice of column signs along the label space glues the
ambient state jets. Only order-zero signed axes are prescribed on labels.
The inverse comparison still takes place in the full Cartesian ambient space. -/
theorem state_descent_of_axes {X : Type*} [TopologicalSpace X] {mark : X → V} (cm : Continuous mark)
    {d : V} (inj : Function.Injective d) (S : C(X,AmbientGerm mark)) (sec_ : ∀ u,(S u).base=u)
    (A : X → Mat) (h : X → BasedFrame d) (point : ∀ u,(h u).point=mark u)
    (inv : ∀ u,S u∈graph (inverseCoord (h u).chart) univ)
    (sign : ∀ u,A=ᶠ[𝓝 u] fun v=>(h u).axes (mark v)) :
    ∃ f : X → Vec 17,∀ u (k : BasedFrame d),k.point=mark u → S u∈graph (inverseCoord k.chart) univ →
      (A=ᶠ[𝓝 u] fun v=>k.axes (mark v)) → f=ᶠ[𝓝 u] fun v=>chartMeridianState k (mark v) := by
  refine ⟨fun u=>chartMeridianState (h u) (mark u),?_⟩
  intro u k ku germ axes
  have around:=nearby_inverse_spectral k
  rw [ku] at around
  have near:=S.continuous.continuousAt (x:=u) |>.eventually ((graph_open _ isOpen_univ).mem_nhds germ)
  filter_upwards [near,cm.continuousAt.eventually around,axes] with v hk sk av
  have hv:=inv v
  have link:=Germ.coe_eq.mp (hv.2.symm.trans hk.2)
  rw [sec_] at link
  have own:=(nearby_inverse_spectral (h v)).self_of_nhds
  rw [point] at own
  have strains : inverseStrain (inverseCoord (h v).chart)=ᶠ[𝓝 (mark v)] inverseStrain (inverseCoord k.chart):=by
    filter_upwards [link.fderiv (𝕜:=ℝ)] with z deriv
    have J : jac (inverseCoord (h v).chart) z=jac (inverseCoord k.chart) z:=by unfold jac; rw [deriv]
    simp only [inverseStrain,J]
  have other : spectralGerm d (inverseStrain (inverseCoord k.chart)) (h v).axes (mark v):=by
    filter_upwards [own,strains] with z sz hz
    exact ⟨sz.1,hz.symm.trans sz.2.1,sz.2.2⟩
  have match_ : (h v).axes (mark v)=k.axes (mark v):=(sign v).self_of_nhds.symm.trans av
  exact (signed_state_germ (axes_germ_of_mark inj other sk match_)).self_of_nhds

/-- Return a field on the open exterior to the paper's ambient label convention.
Germ comparisons at every interior label survive the extension. -/
theorem exterior_extend_germs {r : ℝ} {Y : Type*} [Nonempty Y] (f : Domain r → Y) :
    ∃ F : P → Y,∀ (u : Domain r) (g : P → Y),(f=ᶠ[𝓝 u] fun v=>g v.val) → F=ᶠ[𝓝 u.val] g := by
  classical
  let U : Set P:={p | r<p 0}
  let F (p : P):=if h : p∈U then f ⟨p,h⟩ else Classical.ofNonempty
  refine ⟨F,?_⟩
  intro u g eq
  have op : IsOpen U:=isOpen_lt continuous_const (continuous_apply 0)
  have lift : ∀ᶠ v in 𝓝 u,F v.val=g v.val:=eq.mono fun v h=>by simpa [F,v.property] using h
  have pushed : ∀ᶠ p in Filter.map ((↑) : Domain r → P) (𝓝 u), F p=g p:=lift
  have mapEq : Filter.map ((↑) : Domain r → P) (𝓝 u)=𝓝 (u.val):=op.isOpenEmbedding_subtypeVal.map_nhds_eq u
  rw [←mapEq]
  exact pushed

end
end Ericksen.Plane.ScrewExterior
