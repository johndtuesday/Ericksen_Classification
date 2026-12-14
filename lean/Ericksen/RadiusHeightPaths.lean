import Ericksen.RadiusHeightLifts
namespace Ericksen.OneTwist
open Set Filter Topology
open scoped unitInterval ContDiff
noncomputable section

/-- Every unit-time trajectory of the target field r v lifts from its
specified preimage. The source solution exists up to both endpoints. -/
theorem radius_height_lift_path (P : ℝ × ℝ → ℝ × ℝ) (an : ∀ p,AnalyticAt ℝ P p)
    (pos : ∀ p,0<(P p).1) {c : ℝ} (hc : 0<c) (low : radiusHeightLower P c) (e v : ℝ × ℝ)
    (T : ℝ → ℝ × ℝ) (st : T 0=P e)
    (target : ∀ t∈Icc (0:ℝ) 1,HasDerivAt T ((T t).1 • v) t) :
    ∃ L : C(I,ℝ × ℝ),L 0=e ∧ ∀ t : I,P (L t)=T t := by
  obtain ⟨W,sw,bd,push⟩:=radius_height_bounded_field P an pos hc low v
  obtain ⟨f,base,de⟩:=bounded_unit_solution W sw bd e
  let B:= (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v
  have eq (t) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt (P ∘ f) (B (P (f t))) t:=by
    simpa only [push] using ((an (f t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (de t ht))
  have same:=ODE_solution_unique (v:=fun _ : ℝ=>B) (fun _=>B.lipschitz)
    (fun t ht=>(eq t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(eq t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht=>(target t ht).continuousAt.continuousWithinAt)
    (fun t ht=>(target t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by change P (f 0)=T 0;rw [base,st])
  exact ⟨⟨fun t=>f t,continuousOn_iff_continuous_restrict.mp (fun t ht=>(de t ht).continuousAt.continuousWithinAt)⟩,
    base,fun t=>same t.2⟩

/-- A continuous family of target paths and a continuous choice of starting
points give a continuous family of endpoints. The vector v may vary with the label. -/
theorem radius_height_endpoint_family {A : Type*} [TopologicalSpace A] (P : ℝ × ℝ → ℝ × ℝ)
    (an : ∀ p,AnalyticAt ℝ P p) (pos : ∀ p,0<(P p).1) {c : ℝ} (hc : 0<c) (low : radiusHeightLower P c)
    (e : C(A,ℝ × ℝ)) (v : A → ℝ × ℝ) (T : A → ℝ → ℝ × ℝ)
    (ct : Continuous (fun w : I × A=>T w.2 w.1)) (st : ∀ a,T a 0=P (e a))
    (target : ∀ a t,t∈Icc (0:ℝ) 1 → HasDerivAt (T a) ((T a t).1 • v a) t) :
    ∃ s : C(A,ℝ × ℝ),∀ a,P (s a)=T a 1 := by
  choose L start path using fun a=>radius_height_lift_path P an pos hc low (e a) (v a) (T a) (st a) (target a)
  let H : C(I × A,ℝ × ℝ):=⟨_,ct⟩
  let lift:=fun w : I × A=>L w.2 w.1
  have loc:=(radius_height_local_inverse P an pos hc low).2
  have continuousLift : Continuous lift:=loc.continuous_lift (T2Space.isSeparatedMap P) H (funext fun w=>path w.2 w.1)
    (by change Continuous (fun a=>L a 0);simp_rw [start];exact e.continuous) (fun a=>(L a).continuous)
  exact ⟨⟨fun a=>L a 1,continuousLift.comp ((show Continuous (fun _ : A=>(1:I)) from continuous_const).prodMk continuous_id)⟩,
    fun a=>path a 1⟩
end
end Ericksen.OneTwist
