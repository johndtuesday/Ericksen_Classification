import Ericksen.PolarHorizontalRemainder

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes

/-- At fixed spectrum each horizontal entry of the actual stress remainder
is O(r²), uniformly over all lifted angular marks of a positive subcap.
The transverse labels may be chosen in either order. -/
theorem pole_horizontal_remainder_quadratic {d c q U spinRate S e s δ B i}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U spinRate S)
    (H : PoleMatchedDevelopment g) (L : PoleIsolatedLabel g e i s δ B)
    (j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∃ t : ℝ, 0<t ∧ t≤s ∧ ∃ K : ℝ, 0≤K ∧ ∀ z : poleSide e, poleSideRadius z≤t →
      let f := g.frame (poleUnitLabel z.val)
      ∀ a b : Fin 2, |poleAngleRemainder f i j k f.chart.base.coords a.castSucc b.castSucc| ≤ K*(poleSideRadius z)^2 := by
  obtain ⟨t,pt,ts,fl⟩ := pole_horizontal_length_floor pos inj g H L
  obtain ⟨C,pC,sel⟩ := pole_selected_director_tilt pos inj g H L
  obtain ⟨D,pD,ax⟩ := pole_other_director_axial pos inj g H L
  let v := |(d i)⁻¹-(d k)⁻¹|
  let w := |(d j)⁻¹-(d k)⁻¹|
  have pv : 0≤v := abs_nonneg _
  have pw : 0≤w := abs_nonneg _
  refine ⟨t,pt,ts,v*C^2+2*w*D^2,by positivity,?_⟩
  intro z hz f a b
  let r := poleSideRadius z
  let A := fun n => poleDirector f n f.chart.base.coords
  have pr : 0≤r := (Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).le
  have floor := fl z hz j ij.symm
  have nz : 0 < horizontalLengthSq (A j) := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) floor
  have es := sel z (hz.trans ts)
  have ea : |A j 2|≤D*r := ax z (hz.trans ts) j ij.symm
  have square : (A j 2)^2 ≤ (D*r)^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ea 2
  have ai : |A i a.castSucc*A i b.castSucc| ≤ (C*r)^2 := by
    rw [abs_mul,pow_two]; exact mul_le_mul (es a) (es b) (abs_nonneg _) (mul_nonneg pC pr)
  have gram := (pole_director_germ pos inj f).self_of_nhds.1
  have aj : |A j a.castSucc*A j b.castSucc| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (pole_ruler_entry_le_one gram j _)).trans (pole_ruler_entry_le_one gram j _)
  have proj : |A j a.castSucc*A j b.castSucc| / horizontalLengthSq (A j) ≤ 2 := by
    apply (div_le_iff₀ nz).mpr; linarith only [aj,floor]
  rw [(pole_horizontal_remainder_entry f pos inj i j k ij ik jk).self_of_nhds nz a b]
  apply (abs_sub ..).trans
  simp only [abs_mul,abs_div,abs_of_pos (show 0 < horizontalLengthSq (poleDirector f j f.chart.base.coords) from nz),abs_of_nonneg (sq_nonneg (poleDirector f j f.chart.base.coords 2))]
  change v * (|A i a.castSucc| * |A i b.castSucc|) +
    w * (A j 2)^2 * (|A j a.castSucc| * |A j b.castSucc|) / horizontalLengthSq (A j) ≤ _
  simp only [abs_mul] at ai proj
  rw [mul_div_assoc]
  calc
    _ ≤ v*(C*r)^2 + (w*(D*r)^2)*2 :=
      add_le_add (mul_le_mul_of_nonneg_left ai pv)
        (mul_le_mul (mul_le_mul_of_nonneg_left square pw) proj (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) nz.le)
          (mul_nonneg pw (sq_nonneg _)))
    _ = _ := by dsimp only [r]; ring

end
end Ericksen.Plane.Dilation
