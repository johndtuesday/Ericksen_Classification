import Ericksen.CompactAffineZero

namespace Ericksen.Plane
noncomputable section
open Set Filter Topology Matrix MvPolynomial Local Phase Frame Cartesian

/-- The seventeen normalized state slots and three measured angular
components in the real coordinates of the compact affine-action lemma. -/
def realAugmentedPoint (z : Vec 17 × V) : AugmentedIndex → ℝ := Sum.elim z.1 z.2

theorem complex_image_real_augmented (K : Set (Vec 17 × V)) :
    complexImage (realAugmentedPoint '' K) = augmentedPoint '' K := by
  have eq (z : Vec 17 × V) : (fun i => (realAugmentedPoint z i : ℂ)) = augmentedPoint z := by
    funext i; cases i <;> rfl
  ext v; constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact ⟨z,hz,(eq z).symm⟩
  · rintro ⟨z,hz,rfl⟩; exact ⟨_,⟨z,hz,rfl⟩,eq z⟩

/-- Conditional physical application, retaining the measured cylinder and
its two prescribed pressure slopes. The ambient flow germs, bracket, and
the independent axial reading of the seventeen state slots are explicit
inputs on the normalized closure. -/
theorem cylinder_from_affine_flow_readings (d : V) (g : P → BasedFrame d) (u : P → V)
    (s t : Generator 0) (k l : ℝ) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (ns : s.spin≠0) (nt : t.spin≠0) (ps : dot s.spin s.translation=0) (pt : dot t.spin t.translation=0)
    (slope : k≠0 ∨ l≠0)
    (input : ∀ y : P,0<y 0 → let f:=g y
      (∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) ∧
      s.field f.chart.base.coords=(∑ i,u y i • (radiusRulers f (y 0) 0).2.2.1 i) ∧
      squareSum (u y)=(y 0)^2*dot s.spin s.spin ∧
      forceSlope (placed f.chart) s f.chart.base.coords=k ∧ forceSlope (inverseCoord f.chart) t f.point=l)
    (kernel : ∀ y : P,0<y 0 → let z:=rotationReading (fun q=>(g q).state) u y
      motionColumns d z.1 (Fin.snoc z.2 0)=0)
    (bound : DimensionBound d) (iso : IsolatedBrackets d) (circle : CircleGeometry)
    (circles : ∀ y : P, 0 < y 0 → ∃ (b : CircleReadings d circle) (v : ℝ),
      b.bracket v = ‖brackets (dilation (y 0) (g y).state)‖)
    (R Z : (AugmentedIndex → ℝ) → AugmentedIndex → ℝ) (hr : ContDiff ℝ 1 R) (hz : ContDiff ℝ 1 Z) :
    let K := closure (rotationReading (fun y => (g y).state) u '' {y | 0 < y 0})
    let S := realAugmentedPoint '' K
    CompleteFlowGerms S R → CompleteFlowGerms S Z →
    (∀ x ∈ S, fderiv ℝ Z x (R x) - fderiv ℝ R x (Z x) = Z x) →
    (∀ z ∈ K, ∃ c : V, c ∉ Submodule.span ℝ {z.2} ∧
      ∀ i : Fin 17, Z (realAugmentedPoint z) (Sum.inl i) = killingColumns d z.1 c i) →
    ∃ z ∈ K, realizedAngularCylinder d s t k l z := by
  intro K S p q bracket read
  rcases closure_dimension_from_state_bound d g u s t k l pos inj ns nt ps pt slope input kernel bound with cyl|dim
  · exact cyl
  let G := dot s.spin s.spin
  have root : (Real.sqrt G)^2 = G := Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (s.spin i))
  obtain ⟨compact,level⟩ := compact_normalized_rotation_image d circle (Real.sqrt G) (fun y => (g y).state) u iso pos inj (by
    intro y hy
    obtain ⟨U,b,_,_,sys⟩ := (g y).system pos inj
    refine ⟨sys.state_mem_scaled b,?_,kernel y hy,circles y hy⟩
    rw [root]
    change (∑ i,(u y i/y 0)^2) = G
    simp_rw [div_pow,←Finset.sum_div]
    change squareSum (u y)/(y 0)^2 = G
    rw [(input y hy).2.2.1]; field_simp [hy.ne',G])
  let y₀ : P := fun _ => 1
  have ne : K.Nonempty := by
    refine ⟨rotationReading (fun y => (g y).state) u y₀,?_⟩
    apply subset_closure
    exact ⟨y₀,(zero_lt_one : (0 : ℝ) < 1),rfl⟩
  have cont : Continuous realAugmentedPoint := continuous_pi fun i => by
    cases i with
    | inl j => exact (continuous_apply j).comp continuous_fst
    | inr j => exact (continuous_apply j).comp continuous_snd
  obtain ⟨_,⟨z,hzK,rfl⟩,zero⟩ := compact_affine_axial_zero S (ne.image _) (compact.image cont)
    (by rwa [complex_image_real_augmented]) R Z hr hz p q bracket
  obtain ⟨c,ind,reading⟩ := read z hzK
  have axial : c ∈ LinearMap.ker (killingColumns d z.1) := by
    apply funext; intro i; exact (reading i).symm.trans (congrFun zero (Sum.inl i))
  obtain ⟨f,a,b,state,point,base,ra,rb,pa,pb,va,vb,coef,push,ka,lb,alt⟩ :=
    realized_cylinder_or_rank_two d g u s t k l pos inj ns nt ps pt slope input hzK (level hzK).2.2
  rcases alt with cyl|rank
  · exact ⟨z,hzK,f,a,b,state,point,base,ra,rb,pa,pb,va,vb,coef,push,ka,lb,cyl⟩
  · exact False.elim (ind (rank.1 ▸ axial))

end
end Ericksen.Plane
