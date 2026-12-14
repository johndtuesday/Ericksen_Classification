import Ericksen.PlanarPolynomialGap

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Polynomial

/-- A point attains the least height in its vertical fiber. -/
def fiberLowest (K : Set (ℝ×ℝ)) (x y : ℝ) : Prop :=
  (x,y)∈K ∧ ∀ t,(x,t)∈K → y≤t

/-- Every occupied fiber of a compact plane set attains its least height. -/
theorem compact_fiber_lowest {K : Set (ℝ×ℝ)} (compact : IsCompact K) {x y : ℝ} (h : (x,y)∈K) :
    ∃ t,fiberLowest K x t ∧ t≤y := by
  let L:=K ∩ {z : ℝ×ℝ | z.1=x}
  have cl : IsCompact L:=compact.inter_right (isClosed_eq continuous_fst continuous_const)
  obtain ⟨⟨a,t⟩,⟨hm,ha⟩,low⟩:=cl.exists_isMinOn (show L.Nonempty from ⟨(x,y),h,rfl⟩) continuous_snd.continuousOn
  change a=x at ha
  subst a
  exact ⟨t,⟨hm,fun v hv=>low ⟨hv,rfl⟩⟩,low ⟨h,rfl⟩⟩

/-- Compactness gives a uniform bound for any fixed power away from the
vertical axis when the horizontal axis meets the set only at the origin. -/
theorem compact_power_away {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    (signs : ∀ z∈K,0≤z.2 ∧ (z.2=0 → z.1=0)) {δ : ℝ} (pδ : 0<δ) (n : ℕ) :
    ∃ C>0,∀ z∈K,δ≤z.1 → z.1^n≤C*z.2 := by
  let L:=K ∩ {z : ℝ×ℝ | δ≤z.1}
  have cl : IsCompact L:=compact.inter_right (isClosed_le continuous_const continuous_fst)
  have pos (z) (hz : z∈L) : 0<z.2:=by
    obtain ⟨nn,inc⟩:=signs z hz.1
    exact lt_of_le_of_ne nn (fun he=>by have e:=inc he.symm;have h : δ≤z.1:=hz.2;linarith)
  by_cases ne : L.Nonempty
  · have ct : ContinuousOn (fun z : ℝ×ℝ=>z.1^n/z.2) L :=
      (continuous_fst.pow n).continuousOn.div continuous_snd.continuousOn (fun z hz=>(pos z hz).ne')
    obtain ⟨w,_,bound⟩:=cl.exists_isMaxOn ne ct
    refine ⟨max 1 (w.1^n/w.2),lt_of_lt_of_le zero_lt_one (le_max_left ..),fun z hz zd=>?_⟩
    apply (div_le_iff₀ (pos z ⟨hz,zd⟩)).mp
    exact (bound ⟨hz,zd⟩).trans (le_max_right ..)
  · exact ⟨1,zero_lt_one,fun z hz hd=>False.elim (ne ⟨z,hz,hd⟩)⟩

/-- A single nonzero polynomial vanishing on the positive fiber minima gives
a uniform power inequality on a compact first-quadrant set with zero inclusion. -/
theorem compact_plane_power_of_boundary {K : Set (ℝ×ℝ)} (compact : IsCompact K)
    (signs : ∀ z∈K,0≤z.1 ∧ 0≤z.2 ∧ (z.2=0 → z.1=0))
    {p : Polynomial (Polynomial ℝ)} (nonzero : p≠0)
    (boundary : ∀ x y,0<x → 0<y → fiberLowest K x y → planePolynomialValue p x y=0) :
    ∃ C>0,∃ n : ℕ,1≤n ∧ ∀ z∈K,z.1^n≤C*z.2 := by
  obtain ⟨n,pn,c,pc,δ,pδ,gap⟩:=plane_polynomial_root_gap p nonzero
  obtain ⟨A,pA,far⟩:=compact_power_away compact (fun z hz=>(signs z hz).2) pδ n
  let C:=max A c⁻¹
  refine ⟨C,lt_of_lt_of_le pA (le_max_left ..),n,pn,?_⟩
  rintro ⟨x,y⟩ hz
  obtain ⟨px,py,_⟩:=signs (x,y) hz
  change x^n≤C*y
  by_cases away : δ≤x
  · exact (far (x,y) hz away).trans (mul_le_mul_of_nonneg_right (le_max_left ..) py)
  by_cases ex : x=0
  · rw [ex,zero_pow (by omega : n≠0)];exact mul_nonneg (pA.le.trans (le_max_left ..)) py
  have xpos:=lt_of_le_of_ne px (Ne.symm ex)
  obtain ⟨t,low,ty⟩:=compact_fiber_lowest compact hz
  obtain ⟨_,pt,zt⟩:=signs (x,t) low.1
  have tpos:=lt_of_le_of_ne pt (fun et=>ex (zt et.symm))
  have h : c*x^n≤t:=le_of_not_gt (fun bad=>(gap x t xpos (lt_of_not_ge away) tpos bad) (boundary x t xpos tpos low))
  calc
    x^n = c⁻¹*(c*x^n) := by field_simp
    _ ≤ c⁻¹*y := mul_le_mul_of_nonneg_left (h.trans ty) (inv_nonneg.mpr pc.le)
    _ ≤ C*y := mul_le_mul_of_nonneg_right (le_max_right ..) py

end
end Ericksen.Plane.Dilation
