import Ericksen.FarCircleGeometry

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Filter Topology Metric Local Phase Frame Cartesian

/-- The squared-speed formula is valid at the axis point actually specified
by the physical meridian. -/
theorem axis_speed_profile (t : Generator 0) (ts : t.spin≠0) {q : V}
    (axis : t.rotation (t.field q)=0) (y : V) :
    speedSq t y=pitchSquare t+dot t.spin t.spin*orbitRadiusSq t q y := by
  obtain ⟨o,ao,_,form⟩:=angular_speed_profile t ts
  have nn : dot t.spin t.spin≠0:=fun eq=>ts (dotProduct_self_eq_zero.mp eq)
  have same:=(centripetal_square t o y ts ao).symm.trans (centripetal_square t q y ts axis)
  rw [form,mul_left_cancel₀ (pow_ne_zero 2 nn) same]

/-- On a single physical target meridian, the source radius is at most a
constant times one plus the target radius. The constant is independent of
axial position, pitch clearance and the chosen local representative. -/
theorem exterior_radius_comparison {d r} (pos : ∀ i,0<d i)
    (g : BasedFrame d) (s t : Generator 0) (ss : s.spin≠0) (ts : t.spin≠0) {q}
    (axis : t.rotation (t.field q)=0) (m : PhysicalMeridian t q g.point) :
    ∃ C : ℝ,0<C ∧ ∀ (u : Domain r) (f : BasedFrame d) (δ : ℝ),
      0<u.val 0 → f.point=meridianMark m u → forwardMatch f s t →
      speedSq s f.chart.base.coords=pitchSquare s+dot s.spin s.spin*δ^2 → δ≤C*(1+u.val 0) := by
  let l:=Finset.univ.inf' Finset.univ_nonempty d
  let h:=Finset.univ.sup' Finset.univ_nonempty d
  have pl : 0<l:=(Finset.lt_inf'_iff _).mpr fun i _=>pos i
  have bounds (i) : d i∈Icc l h:=⟨Finset.inf'_le _ (Finset.mem_univ i),Finset.le_sup' _ (Finset.mem_univ i)⟩
  have spinPos (k : Generator 0) (nk : k.spin≠0) : 0<dot k.spin k.spin:=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun eq=>nk (dotProduct_self_eq_zero.mp eq.symm))
  let A:=l*dot s.spin s.spin
  let D:=dot t.spin t.spin
  let P:=pitchSquare t
  have pA : 0<A:=mul_pos pl (spinPos s ss)
  have pD : 0<D:=spinPos t ts
  have ps : 0≤pitchSquare s:=div_nonneg (sq_nonneg _) (spinPos s ss).le
  have pp : 0≤P:=div_nonneg (sq_nonneg _) pD.le
  let C:=Real.sqrt ((P+D)/A)
  have pc : 0<C:=Real.sqrt_pos.mpr (div_pos (add_pos_of_nonneg_of_pos pp pD) pA)
  have coeff : A*C^2=P+D:=by rw [show C^2=(P+D)/A from Real.sq_sqrt (by positivity)]; field_simp
  refine ⟨C,pc,?_⟩; intro u f δ pu point push profile
  let a:=u.val 0
  have bound:=(matched_square_bounds pos bounds f s t push).1
  rw [profile,point,axis_speed_profile t ts axis,meridianMark,(m.coordinate_readings pu (u.val 1)).2] at bound
  have small : A*δ^2≤P+D*a^2:=by dsimp [A,D,P,a]; linarith only [bound,mul_nonneg pl.le ps]
  have b1 : 1≤(1+a)^2:=by nlinarith only [pu,sq_nonneg a]
  have b2 : a^2≤(1+a)^2:=by nlinarith only [pu]
  have bp := add_le_add (mul_le_mul_of_nonneg_left b1 pp) (mul_le_mul_of_nonneg_left b2 pD.le)
  rw [mul_one,←add_mul,←coeff,mul_assoc,←mul_pow] at bp
  have sq := le_of_mul_le_mul_left (small.trans bp) pA
  have nn : 0≤C*(1+a):=mul_nonneg pc.le (by linarith only [pu])
  nlinarith only [sq,nn]

end
end Ericksen.Plane.ScrewExterior
