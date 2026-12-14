import Ericksen.PhysicalTwistedAxis
import Ericksen.RegularCylinderFamilyReturn

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Phase.KillingFlow Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- The complex transverse coordinate of a Cartesian particle. -/
def axisComplex (x : V) : ℂ := ⟨x 0,x 1⟩

/-- Radius, angle, and height recover the cylindrical parameters on an open
slit interval. The Cartesian reconstruction also works on the cut and axis. -/
theorem axis_polar_readings :
    (∀ x : V,cyl ‖axisComplex x‖ (axisComplex x).arg (x 2)=x) ∧
    (∀ v : V,0<v 0 → v 1∈Ioo (-Real.pi) Real.pi →
      ‖axisComplex (F3.source v)‖=v 0 ∧ (axisComplex (F3.source v)).arg=v 1) := by
  constructor
  · intro x;ext i;fin_cases i
    · exact Complex.norm_mul_cos_arg _
    · exact Complex.norm_mul_sin_arg _
    · rfl
  · intro v pr ang
    have e : axisComplex (F3.source v)=(v 0 : ℂ)*(Real.cos (v 1)+Real.sin (v 1)*Complex.I):=by
      apply Complex.ext <;> simp only [axisComplex,F3.source,cyl,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring
    rw [e,Complex.ofReal_cos,Complex.ofReal_sin]
    exact ⟨by rw [norm_mul,Complex.norm_cos_add_sin_mul_I,Complex.norm_real,Real.norm_of_nonneg pr.le,mul_one],
      Complex.arg_mul_cos_add_sin_mul_I pr ⟨ang.1,ang.2.le⟩⟩

/-- A dense connected cylindrical chart inside any prescribed neighborhood
of a Cartesian axis point. The parameter image omits a radial cut but its
closure contains an open three-dimensional neighborhood of the original mark. -/
theorem dense_axis_cylindrical_parameters (z : ℝ) {Ω : Set V} (hood : Ω∈𝓝 (![0,0,z] : V)) :
    ∃ N T : Set V,IsOpen N ∧ (![0,0,z] : V)∈N ∧ N⊆Ω ∧ IsConnected N ∧ IsOpen T ∧ IsConnected T ∧
      (∀ v∈T,0<v 0) ∧ InjOn F3.source T ∧ F3.source '' T⊆N ∧ N⊆closure (F3.source '' T) := by
  obtain ⟨e,pe,within⟩:=Metric.mem_nhds_iff.mp hood
  let lo : V:=![0,-Real.pi,z-e];let hi : V:=![e,Real.pi,z+e]
  have gap (i : Fin 3) : lo i<hi i:=by fin_cases i <;> dsimp [lo,hi] <;> linarith [Real.pi_pos]
  let T:Set V:=Set.univ.pi fun i=>Ioo (lo i) (hi i)
  let N:Set V:={x | ‖axisComplex x‖<e ∧ x 2∈Ioo (z-e) (z+e)}
  have ct : IsConnected T:=by
    refine ⟨⟨fun i=>(lo i+hi i)/2,fun i _=>⟨by linarith [gap i],by linarith [gap i]⟩⟩,?_⟩
    exact (convex_pi (s:=Set.univ) fun i _=>convex_Ioo (lo i) (hi i)).isPreconnected
  have op : IsOpen T:=isOpen_set_pi Set.finite_univ fun _ _=>isOpen_Ioo
  have read:=axis_polar_readings
  have lim : Continuous F3.source:=continuous_iff_continuousAt.mpr fun x=>(F3.source_smooth x).continuousAt
  have toN : F3.source '' T⊆N:=by
    rintro _ ⟨v,hv,rfl⟩
    have rad:=read.2 v (hv 0 (mem_univ _)).1 (hv 1 (mem_univ _))
    exact ⟨rad.1 ▸ (hv 0 (mem_univ _)).2,hv 2 (mem_univ _)⟩
  have dense : N⊆closure (F3.source '' T):=by
    intro x ⟨px,zx⟩
    let v:V:=![‖axisComplex x‖,(axisComplex x).arg,x 2]
    have hv : v∈closure T:=by
      rw [show T=Set.univ.pi (fun i=>Ioo (lo i) (hi i)) from rfl,closure_pi_set]
      intro i _
      change v i ∈ closure (Ioo (lo i) (hi i))
      rw [closure_Ioo (gap i).ne]
      fin_cases i
      · exact ⟨norm_nonneg _,px.le⟩
      · exact ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
      · exact ⟨zx.1.le,zx.2.le⟩
    exact image_closure_subset_closure_image lim ⟨v,hv,read.1 x⟩
  have cpx : Continuous axisComplex:=by
    have e : axisComplex=(fun x:V=>(x 0:ℂ)+(x 1:ℂ)*Complex.I):=by funext x;apply Complex.ext <;> simp [axisComplex]
    rw [e];fun_prop
  refine ⟨N,T,(isOpen_lt cpx.norm continuous_const).inter (isOpen_Ioo.preimage (continuous_apply 2)),?_,?_,
    (ct.image _ lim.continuousOn).subset_closure toN dense,op,ct,fun v hv=>(hv 0 (mem_univ _)).1,?_,toN,dense⟩
  · exact ⟨by change ‖(0:ℂ)‖<e; simpa using pe,by change z-e<z ∧ z<z+e;constructor <;> linarith⟩
  · intro x ⟨rad,ax⟩
    apply within
    apply (dist_pi_lt_iff pe).2;intro i;fin_cases i
    · change dist (x 0) 0<e;rw [Real.dist_eq,sub_zero];exact (Complex.abs_re_le_norm (axisComplex x)).trans_lt rad
    · change dist (x 1) 0<e;rw [Real.dist_eq,sub_zero];exact (Complex.abs_im_le_norm (axisComplex x)).trans_lt rad
    · change dist (x 2) z<e;rw [Real.dist_eq,abs_lt];constructor <;> linarith [ax.1,ax.2]
  · intro u hu v hv eq
    have U:=read.2 u (hu 0 (mem_univ _)).1 (hu 1 (mem_univ _))
    have Vv:=read.2 v (hv 0 (mem_univ _)).1 (hv 1 (mem_univ _))
    rw [eq] at U;ext i;fin_cases i
    · exact U.1.symm.trans Vv.1
    · exact U.2.symm.trans Vv.2
    · exact congrFun eq 2
end
end Ericksen.Variable
