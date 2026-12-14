import Ericksen.PolarScaledJets

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The derivative recovery by contraction against the signed unit director
holds on the physical germ, so it can itself be differentiated. -/
theorem pole_director_recovery_germ {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i a b : Fin 3) :
    (partialD b (fun y => poleDirector f i y a)) =ᶠ[𝓝 f.chart.base.coords] fun y =>
      ∑ k, partialD b (fun z => materialProjectorStress d (placed f.chart) i z a k) y * poleDirector f i y k := by
  filter_upwards [based_meridian_rebase f] with y rebase
  obtain ⟨hy,g,ch,axes⟩ := rebase
  have dr := Tilt.dir_comp (fun _ => basisVector b) _ (pole_director_differentiable pos inj g i) a
  have rec := pole_director_derivative_recovery pos inj g i a (basisVector b)
  change fderiv ℝ (poleDirector g i) _ (basisVector b) a = partialD b (fun z => poleDirector g i z a) _ at dr
  dsimp only at rec
  rw [dr] at rec
  simpa only [partialD,poleDirector,materialColumns,ch,axes] using rec

/-- The actual signed director Hessian is a sum of projector Hessians
contracted with the director and projector gradients contracted with its gradient. -/
theorem pole_director_hessian_reading {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (f : BasedFrame d) (i a b c : Fin 3) :
    let x := f.chart.base.coords
    let T := fun k z => materialProjectorStress d (placed f.chart) i z a k
    let D := poleDirector f i
    partialD c (partialD b (fun y => D y a)) x =
      ∑ k, (partialD c (partialD b (T k)) x * D x k + partialD b (T k) x * partialD c (fun y => D y k) x) := by
  intro x T D
  have reg (k) : ContDiffAt ℝ 2 (T k) x := (material_projector_smooth d f.chart i a k f.chart.hasBase).of_le (by decide)
  have dt (k) : DifferentiableAt ℝ (partialD b (T k)) x :=
    (((reg k).fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt le_rfl
  have du (k) : DifferentiableAt ℝ (fun y => D y k) x := differentiableAt_pi.mp (pole_director_differentiable pos inj f i) k
  have eq := pole_director_recovery_germ pos inj f i a b
  change (fderiv ℝ _ x) (basisVector c) = _
  rw [eq.fderiv_eq]
  change fderiv ℝ (fun y => ∑ k,partialD b (T k) y * D y k) x (basisVector c) = _
  simp only [fderiv_sum (fun k _ => (dt k).mul (du k)),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl; intro k _
  change partialD c (fun y => partialD b (T k) y * D y k) x = _
  have rule := pole_scaled_mul (dt k) (du k) 1 c
  simpa only [poleJetD,poleStep,ite_self,one_mul] using rule

/-- Physical matching gives the isotropically scaled second Cartesian derivatives
of every signed director on the entire half-cap, including all lifted angular marks. -/
theorem pole_raw_director_hessian {d c q U ω S e} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (g : DevelopedPolarFamily d c q U ω S) (H : PoleMatchedDevelopment g) :
    ∃ K : ℝ, 0≤K ∧ ∀ z : poleSide e, poleSideRadius z ≤ 1/2 →
      let f := g.frame (poleUnitLabel z.val)
      ∀ i a b v : Fin 3, (poleSideRadius z)^2 *
        |partialD a (partialD b (fun y => poleDirector f i y v)) f.chart.base.coords| ≤ K := by
  have raw (m : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
    pole_tube_projector_words pos inj g H (1/2) 1 (by norm_num) (by norm_num)
      [m.1,m.2.1] m.2.2.1 m.2.2.2.1 m.2.2.2.2
  choose C _ cap using raw
  obtain ⟨J,pJ,maj⟩ := pole_finite_majorant C
  obtain ⟨B,pB,first⟩ := pole_all_shell_stress_partials (e:=e) pos inj g H
  refine ⟨3*(J+B*(3*B)),by positivity,?_⟩
  intro z sm f i a b v
  let r := poleSideRadius z
  let x := f.chart.base.coords
  let D := poleDirector f i
  let T := fun k y => materialProjectorStress d (placed f.chart) i y v k
  have pr : 0<r := Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
  have mk : x=tubeLogPosition (poleUnitLabel z.val) := g.mark _
  have second (k) : r^2*|partialD a (partialD b (T k)) x|≤J := by
    rw [mk]
    exact (cap (a,b,i,v,k) r z.val.val.2 (Real.cos z.val.val.1) pr
      (le_min (Real.sin_le_one _) sm) ⟨pole_half_cap_height _ sm,Real.abs_cos_le_one _⟩).trans (maj (a,b,i,v,k))
  have dx (k j) : r*|partialD j (T k) x|≤B := by rw [mk]; exact (first z sm i v k).1 j
  have dd (k) : r*|partialD a (fun y => D y k) x| ≤ 3*B := by
    have h := pole_director_rate_bound pos inj f i (basisVector a) pr.le
      (fun s t => by rw [show f.chart.base.coords=_ from mk]; exact (first z sm i s t).1 a) k
    have eq := Tilt.dir_comp (fun _ => basisVector a) _ (pole_director_differentiable pos inj f i) k
    exact (show r*|fderiv ℝ D x (basisVector a) k|≤3*B from h) |> fun h' => by rwa [show fderiv ℝ D x (basisVector a) k = _ from eq] at h'
  have unit (k) : |D x k| ≤ 1 := pole_ruler_entry_le_one (pole_director_germ pos inj f).self_of_nhds.1 i k
  rw [pole_director_hessian_reading pos inj f i v b a]
  change r^2 * |∑ k, (partialD a (partialD b (T k)) x * D x k + partialD b (T k) x * partialD a (fun y => D y k) x)| ≤ _
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (sq_nonneg r)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k : Fin 3, (J+B*(3*B)) := by
      apply Finset.sum_le_sum; intro k _
      apply (mul_le_mul_of_nonneg_left (abs_add ..) (sq_nonneg r)).trans
      rw [mul_add,abs_mul,abs_mul,←mul_assoc]
      apply add_le_add ((mul_le_of_le_one_right (mul_nonneg (sq_nonneg r) (abs_nonneg _)) (unit k)).trans (second k))
      rw [show r^2*(|partialD b (T k) x| * |partialD a (fun y => D y k) x|) =
        (r*|partialD b (T k) x|)*(r*|partialD a (fun y => D y k) x|) by ring]
      exact mul_le_mul (dx k b) (dd k) (mul_nonneg pr.le (abs_nonneg _)) pB
    _ = _ := by simp; ring

end
end Ericksen.Plane.Dilation
