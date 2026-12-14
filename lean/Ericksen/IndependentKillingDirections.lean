import Ericksen.MatchedRotationClosure
import Ericksen.PairedGenerators

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Compatibility

/-- On the given signed frame, each specified zero-rate vector in the
measured polynomial kernel gives a pair of actual Euclidean generators.
The spatial velocity at the mark has the supplied components. -/
theorem paired_of_measured_kernel {d : V} (f : BasedFrame d)
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (v : V)
    (ker : motionColumns d f.state (Fin.snoc v 0)=0) :
    ∃ s t : Generator 0, t.field f.point=∑ i,v i • eigenFrame d f.axes i f.point ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x) := by
  let e := eigenFrame d f.axes
  obtain ⟨P,mark,sub,sp,sys⟩ := f.system pos inj
  have grams (y) (hy : y∈P) := chart_grams f.chart d pos f.axes (sub hy) (sp _ hy).1 (sp _ hy).2
  have unit (i) := (pos i).ne'
  have conn := cartesian_connection sys.op e (measured e d) d unit sys.he
    (fun y hy => measured_brackets e d unit y (grams y hy).1) (fun y hy => (grams y hy).1)
  have motion := realize_frame_kernel f.chart d e sys conn sub unit (fun y hy => (grams y hy).1)
    (fun y hy => (grams y hy).2) mark (Fin.snoc v 0) ker
  have read : spatialPart e f.point (Fin.snoc v 0)=∑ i,v i • e i f.point := by simp [spatialPart]
  rw [show (3:Fin 4)=Fin.last 3 from rfl,Fin.snoc_last] at motion
  have cv (i a) : velocity e cartesianCoords i a = fun z => e i z a := by
    funext z
    exact DFunLike.congr_fun (ContinuousLinearMap.proj a : V →L[ℝ] ℝ).hasFDerivAt.fderiv _
  obtain ⟨t,s,ht,_,N,op,atN,_,push⟩ := generators_of_common_motion f.chart d unit e f.point _ 0 (by
    filter_upwards [sys.op.mem_nhds mark] with z hz
    exact ⟨by simpa only [cv] using (grams z hz).1,(grams z hz).2⟩) motion
  exact ⟨s,t,ht.trans read,forward_push_of_inverse_germ f.chart s t (mem_of_superset (op.mem_nhds atN) push)⟩

/-- Independent zero-rate kernel coordinates give independent matched
velocities in both Cartesian bodies, for the same based chart. -/
theorem independent_kernel_pairs {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) {v w : V} (nv : v≠0) (ind : ∀ a : ℝ,w≠a • v)
    (kv : motionColumns d f.state (Fin.snoc v 0)=0) (kw : motionColumns d f.state (Fin.snoc w 0)=0) :
    ∃ s t h j : Generator 0,
      (∀ᶠ x in 𝓝 f.chart.base.coords, fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x) ∧
          fderiv ℝ (placed f.chart) x (h.field x)=j.field (placed f.chart x)) ∧
      t.field f.point=∑ i,v i • eigenFrame d f.axes i f.point ∧
      j.field f.point=∑ i,w i • eigenFrame d f.axes i f.point ∧
      t.field f.point≠0 ∧ (∀ a : ℝ,j.field f.point≠a • t.field f.point) ∧
      s.field f.chart.base.coords≠0 ∧ (∀ a : ℝ,h.field f.chart.base.coords≠a • s.field f.chart.base.coords) := by
  obtain ⟨s,t,tv,st⟩ := paired_of_measured_kernel f pos inj v kv
  obtain ⟨h,j,jw,hj⟩ := paired_of_measured_kernel f pos inj w kw
  let E i := eigenFrame d f.axes i f.point
  have fr := f.frame.self_of_nhds
  have gr := (chart_grams f.chart d pos f.axes (f.chart.mapsTo _ f.chart.hasBase) fr.2.1 fr.2.2.1).1
  have read (a : V) (i : Fin 3) : dot (∑ k,a k • E k) (E i)=a i*d i := by
    simpa only [dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using dot_combination gr a i
  have coord (a : V) (i : Fin 3) : a i=dot (∑ k,a k • E k) (E i)/d i := by
    rw [read,mul_div_cancel_right₀ _ (pos i).ne']
  have nt : t.field f.point≠0 := by
    intro z; apply nv; funext i
    rw [coord v i,←tv,z]; simp [dot]
  have ji (a : ℝ) : j.field f.point≠a • t.field f.point := by
    intro eq; apply ind a; funext i
    have mul : dot (a • t.field f.point) (E i)=a*dot (t.field f.point) (E i) := by
      change dotProduct (a • t.field f.point) (E i)=_; rw [smul_dotProduct]; rfl
    rw [coord w i,←jw,eq,mul,tv,read]; change _=a*v i; field_simp [(pos i).ne']; ring
  have first : fderiv ℝ (placed f.chart) f.chart.base.coords (s.field f.chart.base.coords)=t.field f.point := st.self_of_nhds
  have second : fderiv ℝ (placed f.chart) f.chart.base.coords (h.field f.chart.base.coords)=j.field f.point := hj.self_of_nhds
  exact ⟨s,t,h,j,st.and hj,tv,jw,nt,ji,fun z => nt (by simpa [z] using first.symm),
    fun a eq => ji a (by rw [←second,eq,map_smul,first])⟩

end
end Ericksen.Plane
