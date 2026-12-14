import Ericksen.ExteriorPrincipalLines
import Ericksen.PhysicalMeridianJet

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility

/-- At a common mark, equality of the two signed frames removes every locally
constant column sign of two smooth diagonalizations of the same strain germ. -/
theorem axes_germ_of_mark {d : V} (inj : Function.Injective d) {T A B : V → Mat} {x : V}
    (a : spectralGerm d T A x) (b : spectralGerm d T B x) (atMark : A x=B x) :
    A=ᶠ[𝓝 x] B := by
  obtain ⟨s,_,same⟩:=spectral_column_sign_germ inj
    (fun i j=>(a.self_of_nhds.2.2 i j).continuousAt) (fun i j=>(b.self_of_nhds.2.2 i j).continuousAt)
    (a.and b |>.mono fun _ h=>⟨h.1.1,h.2.1,h.1.2.1.symm.trans h.2.2.1⟩)
  have one (i) : s i=1:=by
    have col : ∑ k,A x k i*A x k i=1:=by simpa [Matrix.mul_apply] using congrArg (fun M : Mat=>M i i) a.self_of_nhds.1
    have fix (k) : A x k i=A x k i*s i:=by calc
      A x k i=B x k i := by rw [atMark]
      _=_ := same.self_of_nhds _ _
    calc
      s i=(∑ k,A x k i*A x k i)*s i:=by rw [col,one_mul]
      _=∑ k,A x k i*A x k i:=by simp only [Finset.sum_mul,mul_assoc,←fix]
      _=1:=col
  filter_upwards [same] with y hy
  ext k i
  simp only [hy k i,one,mul_one]

/-- Directional derivatives through any number of slots respect full ambient
germ agreement of both the moving frame and the measured function. -/
theorem jet_germ_congr {n : ℕ} {e f : Fin 3 → V → V} {F G : V → Vec n} {x : V}
    (frame : ∀ i,e i=ᶠ[𝓝 x] f i) (read : F=ᶠ[𝓝 x] G) :
    jet e F=ᶠ[𝓝 x] jet f G := by
  have slots (j : Fin n) : (fun z=>F z j)=ᶠ[𝓝 x] fun z=>G z j:=read.mono fun _ h=>congrFun h j
  have allDer:=Filter.eventually_all.mpr (fun j=>(slots j).fderiv (𝕜:=ℝ))
  filter_upwards [allDer,Filter.eventually_all.mpr frame] with y der axes
  funext k
  dsimp only [jet,along]
  rw [der,axes]

/-- Equal ambient germs of the signed axes determine all seventeen state
readings as germs, including both levels of Cartesian directional derivatives. -/
theorem signed_state_germ {d : V} {g h : BasedFrame d} {x : V} (axes : g.axes=ᶠ[𝓝 x] h.axes) :
    chartMeridianState g=ᶠ[𝓝 x] chartMeridianState h := by
  let E:=eigenFrame d g.axes
  let F:=eigenFrame d h.axes
  have frame (i) : E i=ᶠ[𝓝 x] F i := axes.mono (fun _ hy=>by funext a; simp [E,F,eigenFrame,hy])
  have brackets_ (i j) : bracket (E i) (E j)=ᶠ[𝓝 x] bracket (F i) (F j):=by
    filter_upwards [(frame i).fderiv (𝕜:=ℝ),(frame j).fderiv (𝕜:=ℝ),frame i,frame j] with y di dj ei ej
    simp only [bracket,di,dj,ei,ej]
  have measured_ : measured E d=ᶠ[𝓝 x] measured F d:=by
    filter_upwards [Filter.eventually_all.mpr (fun i=>Filter.eventually_all.mpr (brackets_ i)),Filter.eventually_all.mpr frame] with y br ef
    funext k
    simp only [measured,br,ef]
  have jet1:=jet_germ_congr frame measured_
  have q : qValue E (measured E d)=ᶠ[𝓝 x] qValue F (measured F d):=
    jet1.mono fun _ hj=>funext fun k=>congrFun hj (qSlot k)
  have jet2:=jet_germ_congr frame q
  filter_upwards [measured_,q,jet2] with y hm hq hj
  change state17 E (measured E d) y=state17 F (measured F d) y
  have tau : tauValue E (measured E d) y=tauValue F (measured F d) y:=funext fun j=>congrFun hj (tSlot j)
  simp only [state17,state15,hm,hq,tau]

/-- Two actual realizations with the same full inverse germ and the same marked
signed axes have the same full state germ. The common point is required explicitly. -/
theorem state_germ_of_same_inverse {d : V} (inj : Function.Injective d) (g h : BasedFrame d)
    {x : V} (gx : g.point=x) (hx : h.point=x)
    (inv : inverseCoord g.chart=ᶠ[𝓝 x] inverseCoord h.chart) (axes : g.axes x=h.axes x) :
    chartMeridianState g=ᶠ[𝓝 x] chartMeridianState h := by
  have spec (k : BasedFrame d) (pt : k.point=x) : spectralGerm d (inverseStrain (inverseCoord k.chart)) k.axes x:=by
    rw [←pt]
    filter_upwards [inverse_strain_germ k.chart k.inc.1,k.frame] with y hv hs
    exact ⟨hs.2.1,hv.2.trans hs.2.2.1,hs.2.2.2⟩
  have strain : inverseStrain (inverseCoord g.chart)=ᶠ[𝓝 x] inverseStrain (inverseCoord h.chart):=by
    filter_upwards [inv.fderiv (𝕜:=ℝ)] with y hy
    have J : jac (inverseCoord g.chart) y=jac (inverseCoord h.chart) y:=by unfold jac; rw [hy]
    simp only [inverseStrain,J]
  have shared : spectralGerm d (inverseStrain (inverseCoord g.chart)) h.axes x:=by
    filter_upwards [spec h hx,strain] with y hs he
    exact ⟨hs.1,he.trans hs.2.1,hs.2.2⟩
  exact signed_state_germ (axes_germ_of_mark inj (spec g gx) shared axes)

end
end Ericksen.Plane.ScrewExterior
