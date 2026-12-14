import Ericksen.ExteriorCollarPath

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame AmbientGerm unitInterval

/-- A point of a translated circle stays within the old collar when its
center displacement is smaller than the collar width. -/
theorem translated_mark_mem {e : V ≃L[ℝ] V} {R w : ℝ} {a b y : V}
    (hy : y∈meridianCenters e R b) (distAB : dist b a<w) :
    y∈meridianCollar e R w a := by
  change y-a∈thickening w (planeEmbed e '' sphere (0:ℂ) R)
  change y-b∈planeEmbed e '' sphere (0:ℂ) R at hy
  apply Metric.mem_thickening_iff.mpr
  refine ⟨y-b,hy,?_⟩
  simpa only [dist_eq_norm,show y-a-(y-b)=b-a by abel] using distAB

/-- The analytic inverse germs along a continuously marked meridian lift the
entire label path. The terminal germ has an actual physical representative. -/
theorem tracked_meridian_path {X : Type*} [TopologicalSpace X] {mark : X → V}
    (cm : Continuous mark) (p : ℝ → X) (ct : Continuous p)
    (d : Vec 3) (iso : IsolatedBrackets d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : CircleGeometry) (e : V ≃L[ℝ] V) (axis : unitDirection c.target.spin=e (basisVector 1))
    (o : ℝ → V) (co : ContinuousOn o (Icc 0 1))
    (band : ∀ v∈Icc (0:ℝ) 1,admissibleMeridian c e (o v))
    (circle : ∀ v∈Icc (0:ℝ) 1,mark (p v)∈meridianCenters e c.radius (o v)) (start : V → V)
    (seed : AnalyticAt ℝ start (mark (p 0)))
    (init : ∀ y∈meridianCenters e c.radius (o 0),realizedInverseAt d c start y) :
    ∃ L : C(I,AmbientGerm mark), L 0=sheet start (p 0) ∧ (∀ v : I,(L v).base=p v) ∧
      ∃ H : V → V, L 1=sheet H (p 1) ∧ AnalyticAt ℝ H (mark (p 1)) ∧
        realizedInverseAt d c H (mark (p 1)) := by
  obtain ⟨w,pw,steps⟩:=finite_meridian_chain d iso pos inj c e axis
  obtain ⟨n,pn,mesh⟩:=path_mesh_segments o co (half_pos pw)
  have pn' : 0<(n:ℝ):=by exact_mod_cast pn
  let τ (i : ℕ):ℝ := (i:ℝ)/n
  have order : StrictMono τ:=fun i j hij=>div_lt_div_of_pos_right (by exact_mod_cast hij) pn'
  have z : τ 0=0 := by simp [τ]
  have one : τ n=1 := by simp [τ,pn'.ne']
  have valid (i) (hi : i≤n) : τ i∈Icc (0:ℝ) 1:=⟨z ▸ order.monotone (Nat.zero_le i),one ▸ order.monotone hi⟩
  have small (i) (hi : i<n) : dist (o (τ (i+1))) (o (τ i))<w/2 :=
    mesh i hi _ ⟨order.monotone (Nat.le_succ _),le_rfl⟩
  obtain ⟨H,chain,real⟩:=steps (fun i=>o (τ i)) n start (fun i hi=>band _ (valid i hi)) small (by simpa [z] using init)
  have inner (i) (hi : i<n) (v) (hv : v∈Icc (τ i) (τ (i+1))) :
      mark (p v)∈meridianCollar e c.radius w (o (τ i)) :=
    translated_mark_mem (circle _ ⟨(valid i hi.le).1.trans hv.1,hv.2.trans (valid _ hi).2⟩)
      ((mesh i hi v hv).trans (half_lt_self pw))
  obtain ⟨L,cL,beginL,track,endL,an⟩:=lift_collar_chain cm p ct τ order chain
    (by simpa [z] using seed) (fun i hi=>circle _ (valid i hi)) inner
  rw [z,one] at cL track
  rw [z] at beginL
  rw [one] at endL an real
  exact ⟨⟨fun v=>L v,continuousOn_iff_continuous_restrict.mp cL⟩,beginL,
    fun v=>track v v.property,H,endL,an,real _ (circle _ ⟨zero_le_one,le_rfl⟩)⟩

end
end Ericksen.Plane.ScrewExterior
