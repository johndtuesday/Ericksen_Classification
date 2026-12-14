import Ericksen.PolarProjectorOrbitLaw

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair
open scoped ContDiff

/-- Resolve the derivative along a matched similarity into the two scaled
horizontal derivatives and the physical axial derivative. The signed
height is kept in the formula. -/
theorem pole_resolve_axial_derivative (L : V→L[ℝ]ℝ) {u α β z l A B D : ℝ}
    (pl : 0<l) (height : l≤|z|) (pu : 0≤u) (pD : 0≤D)
    (sx : |α|≤D) (sy : |β|≤D)
    (vx : u*|L (basisVector 0)|≤B) (vy : u*|L (basisVector 1)|≤B)
    (orbit : |L (![u*α,u*β,z]:V)|≤A) :
    |L (basisVector 2)|≤(A+2*D*B)/l := by
  let v:V:=![u*α,u*β,z]
  have solve : z*L (basisVector 2)=L v-α*(u*L (basisVector 0))-β*(u*L (basisVector 1)):=by
    have eq:=congrArg L (basis_sum v)
    simp only [map_add,map_sum,map_smul,smul_eq_mul,Fin.sum_univ_three] at eq
    change u*α*L (basisVector 0)+u*β*L (basisVector 1)+z*L (basisVector 2)=L v at eq
    linarith only [eq]
  have h (i : Fin 3) (k : ℝ) (hk : |k|≤D) (hi : u*|L (basisVector i)|≤B) :
      |k*(u*L (basisVector i))|≤D*B:=by
    rw [abs_mul,abs_mul,abs_of_nonneg pu]
    exact mul_le_mul hk hi (mul_nonneg pu (abs_nonneg _)) pD
  have tri:=abs_sub (L v-α*(u*L (basisVector 0))) (β*(u*L (basisVector 1)))
  have oth:=abs_sub (L v) (α*(u*L (basisVector 0)))
  have zz : |z| * |L (basisVector 2)|≤A+D*B+D*B:=by
    rw [←abs_mul,solve];exact tri.trans (add_le_add (oth.trans (add_le_add orbit (h 0 α sx vx))) (h 1 β sy vy))
  apply (le_div_iff₀ pl).mpr
  linarith only [zz,mul_le_mul_of_nonneg_right height (abs_nonneg (L (basisVector 2)))]

/-- On any compact height slab away from zero, the *unscaled* longitudinal
Cartesian derivative of every principal projector entry is bounded. Both
signed poles and arbitrary sheet numbers share the same estimate. -/
theorem pole_tube_longitudinal_projector_bound {d c q U spinRate S} (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U spinRate S) (H : PoleMatchedDevelopment g)
    (l h : ℝ) (pl : 0<l) (ord : l≤h) (i a b : Fin 3) :
    ∃ K : ℝ,0≤K ∧ ∀ u θ z : ℝ,0<u → u≤min 1 l → |z|∈Icc l h →
      let y:V:=![Real.log u,θ,z]
      let f:=g.frame y
      let T:=fun x=>materialProjectorStress d (placed f.chart) i x a b
      DifferentiableAt ℝ T (tubeLogPosition y) ∧ |partialD 2 T (tubeLogPosition y)|≤K := by
  let Y:=polarRulerGenerator c.material U
  have cy : Y.field 0=0:=by rw [pole_posed_velocity _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero)];simp
  obtain ⟨K0,p0,dx⟩:=pole_tube_projector_words pos inj g H l h pl ord [0] i a b
  obtain ⟨K1,p1,dy⟩:=pole_tube_projector_words pos inj g H l h pl ord [1] i a b
  let B:=max K0 K1
  let D:=1+|spinRate|
  let A:=2*‖Y.rotation‖
  have pB : 0≤B:=p0.trans (le_max_left ..)
  refine ⟨(A+2*D*B)/l,by dsimp [A,D];positivity,?_⟩
  intro u θ z pu small ht y f T
  let p:=tubeLogPosition y
  let L:=fderiv ℝ T p
  have mark : f.chart.base.coords=p:=g.mark y
  have reg : DifferentiableAt ℝ T p:=by rw [←mark];exact (material_projector_smooth d f.chart i a b f.chart.hasBase).differentiableAt (by simp)
  have step (j : Fin 3) : cartWord (fun j _=>basisVector j) T [j] p=L (basisVector j):=rfl
  have b0 : u*|L (basisVector 0)|≤B:=by
    apply le_trans _ (le_max_left ..);simpa only [List.length_cons,List.length_nil,zero_add,pow_one,step] using dx u θ z pu small ht
  have b1 : u*|L (basisVector 1)|≤B:=by
    apply le_trans _ (le_max_right ..);simpa only [List.length_cons,List.length_nil,zero_add,pow_one,step] using dy u θ z pu small ht
  have along:=pole_projector_orbit_bound pos inj f Y c.spatial 0 q cy H.target
    (developed_frame_match g H.source H.target H.ort H.det H.spin H.physical y) i a b
  let α:=Real.cos θ-spinRate*Real.sin θ
  let β:=Real.sin θ+spinRate*Real.cos θ
  have vel : Y.field p=![u*α,u*β,z]:=by
    rw [pole_posed_velocity _ _ H.ort H.det _ H.spin (H.source ▸ c.source_zero)]
    ext k;fin_cases k <;> simp [p,y,tubeLogPosition,cyl,Real.exp_log pu,α,β] <;> ring
  rw [mark,vel] at along
  have rad (t : ℝ) (bd : |t|≤1) : |spinRate*t|≤|spinRate|:=by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) bd
  exact ⟨reg,pole_resolve_axial_derivative L pl ht.1 pu.le (by dsimp [D];positivity)
    ((abs_sub ..).trans (add_le_add (Real.abs_cos_le_one _) (rad _ (Real.abs_sin_le_one _))))
    ((abs_add_le ..).trans (add_le_add (Real.abs_sin_le_one _) (rad _ (Real.abs_cos_le_one _)))) b0 b1 along⟩

end
end Ericksen.Plane.Dilation
