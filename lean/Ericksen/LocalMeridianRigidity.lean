import Ericksen.MeridianCurrentPressure
import Ericksen.RealAnalyticPrimitive
import Mathlib.Topology.Connected.LocallyConnected

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Local Phase Frame Cartesian Matrix Meridian

/-- On a connected open portion of the positive norm locus, signed
volume constructs an analytic latitude from the single physical germ.
The pressure of that same germ propagates the uniform distortion and
axial bounds throughout this portion. -/
theorem positive_component_meridian_bounds {d : V} {G : P → P} {k u : ℝ} {U : Set ℝ}
    (op : IsOpen U) (conn : IsPreconnected U) (inside : U ⊆ Ioo (-1:ℝ) 1) (hu : u∈U) (hk : 0<k)
    (m : RealizedMeridianMark d G k (unitMeridian u)) {N : ℝ → ℝ}
    (ng : N =ᶠ[𝓝 u] meridianNormProfile G) (an : AnalyticOnNhd ℝ N U) (pos : ∀ t∈U,0<N t) :
    ∃ y : ℝ → ℝ,y =ᶠ[𝓝 u] meridianLatitude G ∧ AnalyticOnNhd ℝ y U ∧
      ∀ t∈U,let T := (diagonal d).trace
            1≤T^2*N t ∧ N t≤T ∧ 0<1-(y t)^2 ∧ k^2*N t*(1-(y t)^2)≤T*(1-t^2) := by
  let v := fun t => 1/(k*(Real.sqrt (N t))^3)
  have rn (t : ℝ) (ht : t∈U) := meridian_sqrt_analytic (an t ht) (pos t ht)
  have av : AnalyticOnNhd ℝ v U := fun t ht => analyticAt_const.div (analyticAt_const.mul ((rn t ht).pow 3))
    (mul_pos hk (pow_pos (Real.sqrt_pos.mpr (pos t ht)) 3)).ne'
  obtain ⟨y,base,ay,dy⟩ := analytic_interval_primitive op conn hu av (meridianLatitude G u)
  have volume := (one_meridian_angular_equations (inside hu) m).2
  have eq := stationary_longitude_germ (f:=fun t => y t-meridianLatitude G t) (by
    filter_upwards [ng,op.mem_nhds hu,volume] with t same ht actual
    have der := dy t ht
    change HasDerivAt y (1/(k*Real.sqrt (N t)^3)) t at der
    rw [same] at der
    have z : HasDerivAt (fun t => y t-meridianLatitude G t) 0 t := by simpa only [sub_self] using der.sub actual
    apply z.hasFDerivAt.congr_fderiv; ext; simp)
  have yg : y =ᶠ[𝓝 u] meridianLatitude G := by
    filter_upwards [eq] with t h
    change y t-meridianLatitude G t=y u-meridianLatitude G u at h
    rw [base,sub_self] at h; exact sub_eq_zero.mp h
  let X := placed m.frame.chart ∘ cartesianMeridian
  let Z := fun t => Real.sqrt (N t)*y t
  let H := fun t => N t-(Z t)^2
  have aZ : AnalyticOnNhd ℝ Z U := fun t ht => (rn t ht).mul (ay t ht)
  have aH : AnalyticOnNhd ℝ H U := fun t ht => (an t ht).sub ((aZ t ht).pow 2)
  have ct : Continuous unitMeridian := by
    apply continuous_pi; intro i; fin_cases i
    exact Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
    exact continuous_id
  have gg : ∀ᶠ t in 𝓝 u,G (unitMeridian t)=cylindricalReading (X t) := ct.continuousAt.eventually m.agreement
  have zg : Z =ᶠ[𝓝 u] fun t => X t 2 := by
    filter_upwards [ng,yg,gg,op.mem_nhds hu] with t n lat read ht
    dsimp only [Z]; rw [lat,meridianLatitude,←n,read]
    field_simp [(Real.sqrt_pos.mpr (pos t ht)).ne']; rfl
  have hg : H =ᶠ[𝓝 u] arcRadiusSq X := by
    filter_upwards [ng,zg,gg] with t n z read
    simp [H,n,meridianNormProfile,read,cylindricalReading,arcRadiusSq,z,Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  let L := forceSlope (placed m.frame.chart) (axisRotation 1) m.frame.chart.base.coords
  let F := fun t => L/k-3*m.drift*k*H t
  have aF : AnalyticOnNhd ℝ F U := fun t ht => analyticAt_const.sub (analyticAt_const.mul (aH t ht))
  have press := physical_angular_current_pressure (inside hu) hk m
  have geom := analytic_cylindrical_arc_bounds op conn inside hu m hg zg aH aZ aF (by
    filter_upwards [press,hg] with t p h; simpa only [F,h,L,X] using p)
  refine ⟨y,yg,ay,?_⟩
  intro t ht
  obtain ⟨positive,lo,hi,rad⟩ := geom t ht
  have norm : H t+(Z t)^2=N t := sub_add_cancel _ _
  have R : H t=N t*(1-(y t)^2) := by dsimp only [H,Z]; rw [mul_pow,Real.sq_sqrt (pos t ht).le]; ring
  rw [norm] at lo hi
  rw [R] at positive rad
  exact ⟨lo,hi,pos_of_mul_pos_right positive (pos t ht).le,by rwa [mul_assoc]⟩

/-- The component where the explicit Legendre norm is positive fills
the entire open arc. Its uniform lower bound rules out a first interior
zero. The signed latitude and the two distortion bounds are constructed
from one physical mark without assuming any completed physical quotient. -/
theorem one_mark_global_angular_bounds {d : V} {G : P → P} {k u : ℝ}
    (hu : u∈Ioo (-1:ℝ) 1) (hk : 0<k) (m : RealizedMeridianMark d G k (unitMeridian u)) :
    ∃ N y : ℝ → ℝ,N =ᶠ[𝓝 u] meridianNormProfile G ∧ y =ᶠ[𝓝 u] meridianLatitude G ∧
      AnalyticOnNhd ℝ N (Ioo (-1:ℝ) 1) ∧ AnalyticOnNhd ℝ y (Ioo (-1:ℝ) 1) ∧
      ∀ t ∈ Ioo (-1:ℝ) 1,let T := (diagonal d).trace
        1≤T^2*N t ∧ N t≤T ∧ 0<1-(y t)^2 ∧ k^2*N t*(1-(y t)^2)≤T*(1-t^2) := by
  let I := Ioo (-1:ℝ) 1
  obtain ⟨C,A,B,an,ng,_⟩ := physical_norm_analytic_extension hu m
  let N := legendreExtension C A B
  let positiveSet := I ∩ N ⁻¹' Ioi 0
  let U := connectedComponentIn positiveSet u
  have ov : IsOpen positiveSet := an.continuousOn.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have uv : u∈positiveSet := ⟨hu,by change 0<legendreExtension C A B u; rw [ng.self_of_nhds]; exact (physical_unit_arc_bounds hu m).1⟩
  have ou : IsOpen U := ov.connectedComponentIn
  have uu : u∈U := mem_connectedComponentIn uv
  have take : U ⊆ positiveSet := connectedComponentIn_subset _ _
  have inside : U ⊆ I := fun _ h => (take h).1
  have conn : IsPreconnected U := isPreconnected_connectedComponentIn
  obtain ⟨y,yg,ay,geom⟩ := positive_component_meridian_bounds ou conn inside uu hk m ng
    (fun t ht => an t (inside ht)) (fun _ ht => (take ht).2)
  let T := (diagonal d).trace
  have all : I ⊆ U := by
    apply isPreconnected_Ioo.subset_of_closure_inter_subset ou ⟨u,hu,uu⟩
    let K := closure U ∩ I
    have sub : U ⊆ K := fun _ h => ⟨subset_closure h,inside h⟩
    have cK : IsPreconnected K := conn.subset_closure sub inter_subset_left
    apply cK.subset_connectedComponentIn (sub uu)
    intro t ht
    refine ⟨ht.2,?_⟩
    have a : ContinuousAt (fun z => T^2*N z) t := continuousAt_const.mul (an t ht.2).continuousAt
    have lo : (1:ℝ)≤T^2*N t := ContinuousWithinAt.closure_le ht.1 continuousWithinAt_const a.continuousWithinAt
      (fun z hz => (geom z hz).1)
    change 0<N t
    apply lt_of_not_ge
    intro bad
    linarith only [lo,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg T) bad]
  exact ⟨N,y,ng,yg,an,fun t ht => ay t (all ht),fun t ht => geom t (all ht)⟩

/-- One local normalized physical mark with positive angular rate
calibrates the meridian on an open neighborhood of its original
positive-radius base in the original length units. -/
theorem local_physical_meridian_scales {d : V} {G : P → P} {k : ℝ} {p : P}
    (hp : 0<p 0) (hk : 0<k) (m : RealizedMeridianMark d G k p) :
    ∃ α : ℝ,0<α ∧ ∀ᶠ q in 𝓝 p,G q=![Real.sqrt α*q 0,q 1/(k*α)] := by
  obtain ⟨s,hs,u,hu,eq,n,_,_⟩ := physical_unit_meridian_normalization hp m
  obtain ⟨N,y,ng,yg,an,ay,bounds⟩ := one_mark_global_angular_bounds hu hk n
  have cl := closure_Ioo (by norm_num : (-1:ℝ)≠1)
  obtain ⟨α,ha,h⟩ := sparse_angular_calibration hu hk n ng yg an ay (S:=Ioo (-1:ℝ) 1)
    (T:=(diagonal d).trace) Subset.rfl
    (cl ▸ (show (-1:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num))
    (cl ▸ (show (1:ℝ)∈Icc (-1:ℝ) 1 by constructor <;> norm_num))
    (fun t ht => ⟨(bounds t ht).1,(bounds t ht).2.1,(bounds t ht).2.2.1.le,(bounds t ht).2.2.2⟩)
  rw [←eq] at h
  refine ⟨α,ha,?_⟩
  simpa [div_eq_mul_inv,mul_comm] using unscale_meridian_germ (a:=Real.sqrt α) (b:=1/(k*α)) hs.ne' G p
    (by simpa [div_eq_mul_inv,mul_comm] using h)

end
end Ericksen.Plane
