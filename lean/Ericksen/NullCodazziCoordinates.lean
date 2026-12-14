import Ericksen.AnalyticLeafPrimitive
import Ericksen.NullDevelopingPotential
namespace Ericksen.OneTwist
open Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Pass from the ordered triple (time, lapse, height) to the Cartesian
three-coordinate space of the leafwise integration theorem. -/
def nullCoordinates (q : ℝ × ℝ × ℝ) : V := ![q.1,q.2.1,q.2.2]

/-- Both coordinate identifications are analytic at every point. -/
theorem null_coordinate_identifications (p : ℝ × ℝ × ℝ) (v : V) :
    AnalyticAt ℝ nullCoordinates p ∧ AnalyticAt ℝ (fun y : V => (y 0,y 1,y 2)) v := by
  constructor
  · apply analyticAt_pi_iff.mpr; intro i; fin_cases i
    · exact analyticAt_fst
    · exact analyticAt_fst.comp analyticAt_snd
    · exact analyticAt_snd.comp analyticAt_snd
  · have h (i : Fin 3) := (ContinuousLinearMap.proj i : V →L[ℝ] ℝ).analyticAt v
    exact (h 0).prod ((h 1).prod (h 2))

/-- The actual lapse and height slice derivatives of a differentiable
Cartesian function agree with its two directional readings. -/
theorem null_coordinate_slices {f : V → ℝ} {t x z : ℝ}
    (df : DifferentiableAt ℝ f (![t,x,z] : V)) :
    HasDerivAt (fun s => f ![t,s,z]) (pd 1 f ![t,x,z]) x ∧
    HasDerivAt (fun s => f ![t,x,s]) (pd 2 f ![t,x,z]) z := by
  constructor
  · apply df.hasFDerivAt.comp_hasDerivAt (f:=fun s => (![t,s,z] : V)) x
    apply hasDerivAt_pi.mpr; intro i; fin_cases i <;>
      first | simpa [basisVector] using hasDerivAt_id' x | simpa [basisVector] using hasDerivAt_const x t
            | simpa [basisVector] using hasDerivAt_const x z
  · apply df.hasFDerivAt.comp_hasDerivAt (f:=fun s => (![t,x,s] : V)) z
    apply hasDerivAt_pi.mpr; intro i; fin_cases i <;>
      first | simpa [basisVector] using hasDerivAt_id' z | simpa [basisVector] using hasDerivAt_const z t
            | simpa [basisVector] using hasDerivAt_const z x

/-- Cartesian partial differentiation preserves joint real analyticity. -/
theorem null_partial_analytic {w : V → ℝ} {p : V} (a : AnalyticAt ℝ w p) (i : Fin 3) :
    AnalyticAt ℝ (pd i w) p :=
  ((ContinuousLinearMap.apply ℝ ℝ (basisVector i : V)).analyticAt _).comp a.fderiv

/-- Under the exact archived hypotheses two analytic closed Codazzi rows
on a neighborhood in (time, lapse, height) have a common jointly analytic
Hessian potential in the ordinary Cartesian slice derivatives. -/
theorem null_codazzi_potential (p : ℝ × ℝ × ℝ) (A B C : ℝ → ℝ → ℝ → ℝ)
    (an : ∀ f ∈ [A,B,C], AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) p)
    (closed : ∀ᶠ q in 𝓝 p, nullDz (A q.1) q.2.1 q.2.2 = nullDx (B q.1) q.2.1 q.2.2 ∧
      nullDz (B q.1) q.2.1 q.2.2 = nullDx (C q.1) q.2.1 q.2.2) :
    ∃ w : ℝ → ℝ → ℝ → ℝ, AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => w q.1 q.2.1 q.2.2) p ∧
      ∀ᶠ q in 𝓝 p, nullDx (nullDx (w q.1)) q.2.1 q.2.2=A q.1 q.2.1 q.2.2 ∧
        nullDz (nullDx (w q.1)) q.2.1 q.2.2=B q.1 q.2.1 q.2.2 ∧
        nullDz (nullDz (w q.1)) q.2.1 q.2.2=C q.1 q.2.1 q.2.2 := by
  let o := nullCoordinates p
  let pack (f : ℝ → ℝ → ℝ → ℝ) := fun y : V => f (y 0) (y 1) (y 2)
  let coord (y : V) := (y 0,y 1,y 2)
  have back (y : V) : (![y 0,y 1,y 2] : V)=y := by funext i; fin_cases i <;> rfl
  have ac := (null_coordinate_identifications p o).2
  have analytic (f) (hf : f ∈ [A,B,C]) : AnalyticAt ℝ (pack f) o := by
    exact (show AnalyticAt ℝ (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1 q.2.2) (coord o) from an f hf).comp (f:=coord) ac
  have row (f) (hf : f ∈ [A,B,C]) : ∀ᶠ y in 𝓝 o,
      nullDx (f (y 0)) (y 1) (y 2)=pd 1 (pack f) y ∧ nullDz (f (y 0)) (y 1) (y 2)=pd 2 (pack f) y := by
    filter_upwards [(analytic f hf).eventually_analyticAt] with y dy
    have ds := null_coordinate_slices (t:=y 0) (x:=y 1) (z:=y 2) (f:=pack f) (by rw [back]; exact dy.differentiableAt)
    exact ⟨ds.1.deriv.trans (congrArg _ (back y)),ds.2.deriv.trans (congrArg _ (back y))⟩
  have equations := ac.continuousAt.tendsto.eventually closed
  have curls : ∀ᶠ y in 𝓝 o,pd 2 (pack A) y=pd 1 (pack B) y ∧ pd 2 (pack B) y=pd 1 (pack C) y := by
    filter_upwards [equations,row A (by simp),row B (by simp),row C (by simp)] with y eq da db dc
    exact ⟨da.2.symm.trans (eq.1.trans db.1),db.2.symm.trans (eq.2.trans dc.1)⟩
  obtain ⟨w,aw,xx,xz,zz⟩ := analytic_leaf_hessian (analytic A (by simp)) (analytic B (by simp)) (analytic C (by simp))
    (curls.mono fun _ h => h.1) (curls.mono fun _ h => h.2)
  let W := fun t x z => w ![t,x,z]
  have coords := (null_coordinate_identifications p o).1
  have near (i : Fin 3) := (null_partial_analytic aw i).eventually_analyticAt
  refine ⟨W,aw.comp coords,?_⟩
  have lift {f : V → ℝ} (h : AnalyticAt ℝ f o) : ∀ᶠ q in 𝓝 p,
      nullDx (fun x z => f ![q.1,x,z]) q.2.1 q.2.2=pd 1 f (nullCoordinates q) ∧
      nullDz (fun x z => f ![q.1,x,z]) q.2.1 q.2.2=pd 2 f (nullCoordinates q) := by
    filter_upwards [coords.continuousAt.tendsto.eventually h.eventually_analyticAt] with q dq
    have s := null_coordinate_slices dq.differentiableAt
    exact ⟨s.1.deriv,s.2.deriv⟩
  filter_upwards [eventually_eventually_nhds.mpr (lift aw),lift (null_partial_analytic aw 1),
    lift (null_partial_analytic aw 2),coords.continuousAt.tendsto.eventually (xx.and (xz.and zz))] with q grad hx hz val
  have sliceX : Tendsto (fun x : ℝ => (q.1,x,q.2.2)) (𝓝 q.2.1) (𝓝 q) :=
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
  have sliceZ : Tendsto (fun z : ℝ => (q.1,q.2.1,z)) (𝓝 q.2.2) (𝓝 q) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have gx : (fun x => nullDx (W q.1) x q.2.2) =ᶠ[𝓝 q.2.1] fun x => pd 1 w ![q.1,x,q.2.2] :=
    (sliceX.eventually grad).mono fun _ e => e.1
  have gz : nullDx (W q.1) q.2.1 =ᶠ[𝓝 q.2.2] fun z => pd 1 w ![q.1,q.2.1,z] :=
    (sliceZ.eventually grad).mono fun _ e => e.1
  have k : nullDz (W q.1) q.2.1 =ᶠ[𝓝 q.2.2] fun z => pd 2 w ![q.1,q.2.1,z] :=
    (sliceZ.eventually grad).mono fun _ e => e.2
  exact ⟨gx.deriv_eq.trans (hx.1.trans val.1),gz.deriv_eq.trans (hx.2.trans val.2.1),
    k.deriv_eq.trans (hz.2.trans val.2.2)⟩

end
end Ericksen.OneTwist
