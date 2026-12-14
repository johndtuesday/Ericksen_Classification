import Ericksen.PolarAlignedDirectorBounds

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- At a matched shell mark the excess of the target kinetic energy above
a selected principal stretch times the source energy is an exact sum of
the other two modal energies. -/
theorem pole_shell_energy_excess {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g) (z : shellStrip) (i : Fin 3) :
    let f:=g.frame (poleUnitLabel z)
    let p:=poleShellSpeeds g z
    dot p.2 p.2-d i*dot p.1 p.1=
      ∑ j∈Finset.univ.erase i,(d j-d i)*(dot p.1 (materialColumns f f.point j))^2 := by
  intro f p
  let b:=fun j=>dot p.1 (materialColumns f f.point j)
  have en:=(marked_velocity_moments f pos inj p.1 i).1
  have law:=(developed_frame_match g H.source H.target H.ort H.det H.spin H.physical (poleUnitLabel z)).self_of_nhds
  have push : fderiv ℝ (placed f.chart) f.chart.base.coords p.1=p.2:=by simpa only [p,poleShellSpeeds,←g.mark] using law
  rw [push] at en
  have base : ∑ j,b j^2=dot p.1 p.1:=unit_ruler_square_sum _ (marked_director_grams f pos inj).1 _
  have sum:=Finset.sum_erase_add (s:=Finset.univ) (fun j=>(d j-d i)*b j^2) (Finset.mem_univ i)
  simp only [sub_self,zero_mul,add_zero] at sum
  change _=∑ j∈Finset.univ.erase i,(d j-d i)*b j^2
  change dot p.2 p.2=∑ j,d j*b j^2 at en
  rw [sum,←base,Finset.mul_sum,en,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro j _;change d j*b j^2-d i*b j^2=_;ring

/-- The physical squared-speed ratio approaches the same selected spectral
value quadratically in radius on the unwrapped cap. -/
theorem pole_selected_ratio_quadratic {d c q U spinRate S} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    {e i s δ B} (L : PoleIsolatedLabel g e i s δ B) :
    ∃ K : ℝ,0≤K ∧ ∀ z : poleSide e,poleSideRadius z≤s →
      |poleShellRatio g z.val-d i|≤K*(poleSideRadius z)^2 := by
  let D:=∑ j,|d j-d i|
  have pD : 0≤D:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  let K:=8*D*B^2
  refine ⟨K,by dsimp [K];positivity,?_⟩;intro z hz
  let r:=poleSideRadius z
  let f:=g.frame (poleUnitLabel z.val)
  let p:=poleShellSpeeds g z.val
  let b:=fun j=>dot p.1 (materialColumns f f.point j)
  have pr : 0≤r:=(Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2).le
  have ps : 1/4≤dot p.1 p.1:=by
    have height : 1/2≤|p.1 2|:=by rw [show p.1 2=_ from (pole_shell_velocity_components g H z.val).1];exact pole_half_cap_height _ (hz.trans L.small)
    have sq:=(sq_le_sq₀ (by norm_num : (0:ℝ)≤1/2) (abs_nonneg _)).mpr height
    rw [sq_abs] at sq
    change _≤dotProduct p.1 p.1;rw [dotProduct,Fin.sum_univ_three];nlinarith only [sq,sq_nonneg (p.1 0),sq_nonneg (p.1 1)]
  have ne : dot p.1 p.1≠0:=by linarith
  have excess:=pole_shell_energy_excess pos inj g H z.val i
  have absEx : |dot p.2 p.2-d i*dot p.1 p.1|≤2*(D*(B*r)^2):=by
    rw [excess];apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j∈Finset.univ.erase i,D*(B*r)^2:=Finset.sum_le_sum fun j hj=>by
        change |(d j-d i)*b j^2|≤D*(B*r)^2
        rw [abs_mul,abs_of_nonneg (sq_nonneg (b j))]
        apply mul_le_mul (Finset.single_le_sum (f:=fun k=>|d k-d i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)) _ (sq_nonneg _) pD
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (L.readings z hz j (Finset.ne_of_mem_erase hj)) 2
      _ = _:=by simp
  have eq : (poleShellRatio g z.val-d i)*dot p.1 p.1=dot p.2 p.2-d i*dot p.1 p.1:=by
    change (dot p.2 p.2/dot p.1 p.1-d i)*dot p.1 p.1=_;rw [sub_mul,div_mul_cancel₀ _ ne]
  rw [←eq,abs_mul,abs_of_pos (by linarith only [ps] : 0<dot p.1 p.1)] at absEx
  dsimp only [K]
  nlinarith only [absEx,mul_le_mul_of_nonneg_left ps (abs_nonneg (poleShellRatio g z.val-d i))]

end
end Ericksen.Plane.Dilation
