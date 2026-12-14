import Ericksen.SphereIndexLocalization

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology

/-- The local planar index is measured on every sufficiently small
positively oriented Euclidean circle about the indicated point. -/
def planarLocalIndex (F : ℂ → ℂ) (p : ℂ) (k : ℤ) : Prop :=
  ∃ R : ℝ,0<R ∧ ∀ r,0<r → r<R → hasCircleIndex (fun t=>F (circleMap p r t)) k

/-- Integer powers multiply the winding, including negative exponents. -/
theorem circle_index_integer_power {f : ℝ → ℂ} {j : ℤ} (h : hasCircleIndex f j) (k : ℤ) :
    hasCircleIndex (fun t=>f t ^ k) (k*j) := by
  obtain ⟨cf,pf,nz,B,cB,polar,turn⟩:=h
  refine ⟨continuous_iff_continuousAt.mpr (fun t=>cf.continuousAt.zpow₀ k (Or.inl (nz t))),
    fun t=>congrArg (fun a : ℂ=>a^k) (pf t),fun t=>zpow_ne_zero _ (nz t),
    fun t=>(k:ℝ)*B t,continuous_const.mul cB,fun t=>?_,fun t=>?_⟩
  · rw [norm_zpow,←circleMap_zero_zpow,polar]
  · simp only [turn,Int.cast_mul];ring

/-- A translated monomial contributes its exponent on every positive
circle centered at its zero. -/
theorem circle_index_centered_power (p : ℂ) (r : ℝ) (hr : 0<r) (k : ℤ) :
    hasCircleIndex (fun t=>(circleMap p r t-p)^k) k := by
  have h : hasCircleIndex (circleMap 0 r) 1 :=
    ⟨continuous_circleMap _ _,periodic_circleMap _ _,fun _=>circleMap_ne_center hr.ne',
      id,continuous_id,by simp [abs_of_pos hr],by simp⟩
  simpa only [circleMap_sub_center,mul_one] using circle_index_integer_power h k

/-- A translated monomial has index zero on any circle whose entire closed
disk misses the center of the monomial. -/
theorem circle_index_offcenter_power (p q : ℂ) (r : ℝ) (hr : 0<r) (small : r<dist q p) (k : ℤ) :
    hasCircleIndex (fun t=>(circleMap q r t-p)^k) 0 := by
  let f (z : ℂ):=(q+(r:ℂ)*z-p)^k
  have off (z : ℂ) (hz : ‖z‖≤1) : q+(r:ℂ)*z-p≠0 := by
    intro bad
    have eq : q-p= -((r:ℂ)*z):=by linear_combination bad
    rw [dist_eq_norm,eq,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at small
    nlinarith only [small,mul_nonneg hr.le (sub_nonneg.mpr hz)]
  have reg : ContinuousOn f (Metric.closedBall 0 1) := by
    intro z hz
    have ct : ContinuousAt (fun w : ℂ=>q+(r:ℂ)*w-p) z:=by fun_prop
    exact (ct.zpow₀ k (Or.inl (off z (by simpa [Metric.mem_closedBall] using hz)))).continuousWithinAt
  simpa [f,circleMap,circleMap_zero] using
    disk_boundary_index_zero f reg (fun z hz=>zpow_ne_zero _ (off z hz))

/-- For an interior point of the unit disk its translated monomial has
boundary winding equal to the signed exponent. -/
theorem circle_index_outer_power (p : ℂ) (inside : ‖p‖<1) (k : ℤ) :
    hasCircleIndex (fun t=>(circleMap 0 1 t-p)^k) k := by
  let r:=1-‖p‖
  have one:=disk_single_zero_excision (fun z=>z-p) p r 1 (continuous_id.sub continuous_const).continuousOn
    (fun _ _ h=>sub_ne_zero.mpr h) inside (sub_pos.mpr inside) (by dsimp [r];linarith)
    (by simpa using circle_index_centered_power p r (sub_pos.mpr inside) 1)
  simpa using circle_index_integer_power one k

/-- Multiplication adds the local indices at a common center. -/
theorem planar_local_index_product {F G : ℂ → ℂ} {p : ℂ} {i j : ℤ}
    (hF : planarLocalIndex F p i) (hG : planarLocalIndex G p j) :
    planarLocalIndex (fun z=>F z*G z) p (i+j) := by
  obtain ⟨R,hR,f⟩:=hF
  obtain ⟨S,hS,g⟩:=hG
  exact ⟨min R S,lt_min hR hS,fun r hr h=>circle_index_product (f r hr (lt_min_iff.mp h).1)
    (g r hr (lt_min_iff.mp h).2)⟩

/-- Local winding is unchanged by equality on a neighborhood of the center. -/
theorem planar_local_index_congr {F G : ℂ → ℂ} {p : ℂ} {k : ℤ}
    (eq : F =ᶠ[𝓝 p] G) (h : planarLocalIndex F p k) : planarLocalIndex G p k := by
  obtain ⟨R,hR,f⟩:=h
  obtain ⟨S,hS,ball⟩:=Metric.mem_nhds_iff.mp eq
  refine ⟨min R S,lt_min hR hS,fun r hr h=>?_⟩
  have same (t : ℝ) : F (circleMap p r t)=G (circleMap p r t):=ball (by
    change dist _ p<S
    rw [dist_eq_norm,circleMap_sub_center,norm_circleMap_zero,abs_of_pos hr]
    exact (lt_min_iff.mp h).2)
  simpa only [same] using f r hr (lt_min_iff.mp h).1

end
end Ericksen.Plane.Dilation
