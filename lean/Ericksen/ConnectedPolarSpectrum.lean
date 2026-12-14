import Ericksen.PolarSpeedReading

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior AmbientGerm

/-- A closed angular cutoff inside the open unwrapped strip is connected
at either pole. Longitude ranges over all real numbers. -/
theorem polar_tube_connected {e η : ℝ} (pole : e=0 ∨ e=Real.pi) (pη : 0<η) :
    IsConnected {z : shellStrip | |z.val.1-e|≤η} := by
  obtain ⟨b,hb⟩:=pole_has_close_label pole pη
  refine ⟨⟨b,hb.le⟩,IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  have eq : (Subtype.val : shellStrip→ℝ×ℝ) '' {z | |z.val.1-e|≤η} =
      (Ioo 0 Real.pi ∩ Icc (e-η) (e+η)) ×ˢ (univ : Set ℝ) := by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      change |w.val.1-e|≤η at hw
      exact ⟨⟨w.property.1,by obtain ⟨h,j⟩:=abs_le.mp hw;constructor <;> linarith⟩,mem_univ _⟩
    · rintro ⟨⟨hw,lo,hi⟩,_⟩
      exact ⟨⟨z,hw,mem_univ _⟩,(show |z.1-e|≤η from abs_le.mpr ⟨by linarith,by linarith⟩),rfl⟩
  rw [eq]
  exact (((convex_Ioo (0:ℝ) Real.pi).inter (convex_Icc ..)).prod (convex_univ : Convex ℝ (univ : Set ℝ))).isPreconnected

/-- At a fixed simple spectrum there is one positive isolation radius valid
for all three labels. -/
theorem spectrum_isolation_radius (d : V) (inj : Function.Injective d) :
    ∃ δ>0,∀ i j : Fin 3,i≠j → 2*δ≤|d i-d j| := by
  classical
  let v:=fun z : Fin 3×Fin 3=>if z.1=z.2 then 1 else |d z.1-d z.2|/2
  have positive (z) : 0<v z:=by dsimp only [v];split_ifs with h;exact zero_lt_one;exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (inj.ne h)))
  obtain ⟨k,_,least⟩:=Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  refine ⟨v k,positive k,fun i j h=>?_⟩
  have low:=least (i,j) (Finset.mem_univ _)
  simp only [v,if_neg h] at low ⊢
  linarith

/-- A continuous scalar on a connected set, confined to disjoint intervals
about the ordered stretches, selects a unique label throughout the set. -/
theorem principal_label_of_connected_reading {X : Type*} [TopologicalSpace X] {K : Set X}
    (conn : IsConnected K) (R : X→ℝ) (ct : ContinuousOn R K) (d : V) {δ : ℝ}
    (sep : ∀ i j : Fin 3,i≠j → 2*δ≤|d i-d j|) (cover : ∀ x∈K,∃ i,|R x-d i|<δ) :
    ∃ i : Fin 3,∀ x∈K,∀ j : Fin 3,|R x-d j|<δ ↔ j=i := by
  classical
  let B (i : Fin 3):=ball (d i) δ
  have unique (t : ℝ) (i j : Fin 3) (h : t∈B i) (k : t∈B j) : i=j:=by
    by_contra ne
    have tri:=dist_triangle (d i) t (d j)
    rw [dist_comm (d i) t] at tri
    change dist t (d i)<δ at h;change dist t (d j)<δ at k
    have large:=sep i j ne
    rw [←Real.dist_eq] at large;linarith
  obtain ⟨x,hx⟩:=conn.nonempty
  obtain ⟨i,hi⟩:=cover x hx
  let A:=⋃ j : {j : Fin 3 // j≠i},B j.val
  have dis : Disjoint (B i) A:=Set.disjoint_left.mpr (by
    intro t h ht;obtain ⟨j,hj⟩:=mem_iUnion.mp ht;exact j.property (unique t j i hj h))
  have sub : R '' K⊆B i ∪ A:=by
    rintro t ⟨z,hz,rfl⟩;obtain ⟨j,jp⟩:=cover z hz
    have h : R z∈B j:=jp
    by_cases eq : j=i
    · exact Or.inl (eq ▸ h)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,eq⟩,h⟩)
  have inB:=IsPreconnected.subset_left_of_subset_union (isOpen_ball (x:=d i) (ε:=δ)) (isOpen_iUnion fun _=>isOpen_ball)
    dis sub (show ((R '' K)∩B i).Nonempty from ⟨R x,⟨x,hx,rfl⟩,hi⟩) (conn.isPreconnected.image _ ct)
  exact ⟨i,fun z hz j=>⟨fun h=>unique _ j i h (inB ⟨z,hz,rfl⟩),fun e=>e ▸ inB ⟨z,hz,rfl⟩⟩⟩

/-- A positive Hölder power controls the entire sufficiently short closed
tube, with strict error margin at its outer boundary. -/
theorem shrink_power_tube {B a δ η : ℝ} (pa : 0<a) (pd : 0<δ) (pη : 0<η) :
    ∃ t>0,t≤η ∧ ∀ s : ℝ,0≤s → s≤t → B*s^a<δ := by
  have near : ∀ᶠ s : ℝ in 𝓝 0,B*s^a<δ :=
    (continuous_const.mul (Real.continuous_rpow_const pa.le)).continuousAt.eventually
      (Iio_mem_nhds (by simpa [Real.zero_rpow pa.ne'] using pd))
  obtain ⟨ε,pe,h⟩:=Metric.mem_nhds_iff.mp near
  exact ⟨min η (ε/2),lt_min pη (half_pos pe),min_le_left ..,fun s ps small=>h (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ps]
    exact (small.trans (min_le_right ..)).trans_lt (half_lt_self pe))⟩

end
end Ericksen.Plane.Dilation
