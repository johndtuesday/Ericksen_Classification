import Ericksen.PolarLineTwistGrowth
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Compatibility Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- One selected material label has zero Cartesian helicity and zero
Frobenius twist at every mark of an open lifted polar tube. -/
def PoleOpenTubeVanishing {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (e : ℝ) (j : Fin 3) : Prop :=
  ∃ a : ℝ,0<a ∧ ∀ x : V,0<x 0 → x 0<a → |x 2-Real.cos e|<1/4 →
    let f:=g.frame (poleRadiusLabel x)
    poleRadiusHelicity g j x=0 ∧ principalTwist (fun y=>(materialColumns f (placed f.chart y)).transpose) j f.chart.base.coords=0

/-- The actual line's own transport, bounded divergence remainder, and
inverse-radius bound for its helicity force zero twist throughout the smaller tube. -/
theorem pole_open_tube_vanishing {d c q U w S e j} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (lines : PoleCompletePrincipalLines g e j) : PoleOpenTubeVanishing g e j := by
  obtain ⟨R,K,C,pr,pk,pc,tube,lines⟩:=lines
  obtain ⟨M,pm,bound⟩:=pole_slab_scaled_helicity g pos inj H
  let a:=min R (min (1/2) (1/(4*(K+1))))
  have pa : 0<a:=lt_min pr (lt_min (by norm_num) (by positivity))
  refine ⟨a,pa,?_⟩
  intro x pb small start
  let b:=x 0
  have cap : b<R:=small.trans_le (min_le_left ..)
  have half : b≤1/2:=small.le.trans ((min_le_right ..).trans (min_le_left ..))
  have scale : b≤1/(4*(K+1)):=small.le.trans ((min_le_right ..).trans (min_le_right ..))
  have prod:=(le_div_iff₀ (by positivity : 0<4*(K+1))).mp scale
  have posb : 0<b:=pb
  have height : K*b*b≤1/4:=by nlinarith [mul_le_mul_of_nonneg_left (show b≤1 by linarith) (mul_nonneg pk posb.le)]
  obtain ⟨f,base,arc⟩:=lines b pb cap (x 1) (x 2) start.le
  have atb : f b=x := by rw [base];ext k;fin_cases k <;> rfl
  let h (t : ℝ):=poleRadiusHelicity g j (f t)
  let A (t : ℝ):=poleDirector (g.frame (poleRadiusLabel (f t))) j
  let p (t : ℝ):=(g.frame (poleRadiusLabel (f t))).chart.base.coords
  let r (t : ℝ):=dot (tubeRadialUnit (f t 1)) (A t (p t))
  let D (t : ℝ):=vectorDiv (A t) (p t)
  let v (t : ℝ):=(-2*D t*h t)/r t
  have laws (t) (ht : t∈Ioc 0 b) : HasDerivAt h (v t) t ∧ |v t+(2/t)*h t|≤(6*C)*|h t| ∧ t*|h t|≤M := by
    obtain ⟨rr,drift,ode,_⟩:=arc t ht
    have thick : K*b*(b-t)≤1/4:=(mul_le_mul_of_nonneg_left (sub_le_self b ht.1.le) (mul_nonneg pk pb.le)).trans height
    have slab : |f t 2-Real.cos e|≤1/2:=by
      have mv:=abs_le.mp (drift.trans thick)
      have sz:=abs_le.mp start.le
      exact abs_le.mpr ⟨by linarith [mv.1,sz.1],by linarith [mv.2,sz.2]⟩
    have px : 0<f t 0:=by rw [rr];exact ht.1
    have data:=tube (f t) px (by rw [rr];exact ht.2.trans_lt cap) slab
    have rad:=data.1
    have matchR : dot (tubeRadialUnit (f t 1)) (poleRadiusDirector g j (f t))=r t:=by
      simp [r,A,p,poleRadiusDirector,g.mark]
    have nz:=abs_pos.mp (lt_of_lt_of_le (by norm_num) rad)
    have der:=pole_principal_helicity_derivative g pos inj j px nz ode
    have rem : |D t-r t/t|≤C:=by simpa only [rr,matchR] using data.2.2.2.2
    rw [matchR] at rad nz
    have exactLaw : r t*v t= -2*h t*D t:=by dsimp only [v];field_simp;ring
    have residual:=pole_own_line_radial_residual (by norm_num : (0:ℝ)<1/3) rad exactLaw rem
    have sep : |f t 2|∈Icc (1/2) 2 := by
      rcases pole with l|l <;> rw [l] at slab
      · rw [Real.cos_zero] at slab
        have pf : 0<f t 2:=by linarith [(abs_le.mp slab).1]
        rw [abs_of_pos pf];exact ⟨by linarith [(abs_le.mp slab).1],by linarith [(abs_le.mp slab).2]⟩
      · rw [Real.cos_pi] at slab
        have pf : f t 2<0:=by linarith [(abs_le.mp slab).2]
        rw [abs_of_neg pf];exact ⟨by linarith [(abs_le.mp slab).2],by linarith [(abs_le.mp slab).1]⟩
    refine ⟨der,?_,?_⟩
    · convert residual using 1;ring
    · simpa only [rr,h] using bound (f t) px (by rw [rr];exact ht.2.trans half) sep j
  have zero:=pole_inverse_radius_twist_zero posb (mul_nonneg (by norm_num) pc) pm
    (fun t ht=>(laws t ht).1) (fun t ht=>(laws t ht).2.1) (fun t ht=>(laws t ht).2.2)
  change poleRadiusHelicity g j (f b)=0 at zero
  rw [atb] at zero
  exact ⟨zero,abs_eq_zero.mp ((pole_twist_eq_abs_helicity pos inj (g.frame (poleRadiusLabel x)) j).trans
    (by change |poleRadiusHelicity g j x|=0;rw [zero,abs_zero]))⟩

/-- The physical input alone supplies one transverse label with complete
inward lines and identically vanishing twist on an open polar tube. -/
theorem pole_physical_open_tube_zero {d c q U w S e i s δ B} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g) (pole : e=0 ∨ e=Real.pi)
    (E : PoleVerifiedPhaseBounds g e) (iso : PoleIsolatedLabel g e i s δ B) :
    ∃ j,j≠i ∧ PoleRadialLine g e j ∧ PoleCompletePrincipalLines g e j ∧ PoleOpenTubeVanishing g e j := by
  obtain ⟨j,hj,rad,lines⟩:=pole_physical_complete_lines g pos inj H pole E iso
  exact ⟨j,hj,rad,lines,pole_open_tube_vanishing g pos inj H pole lines⟩
end
end Ericksen.Plane.Dilation
