import Ericksen.PolarOrbitCoefficients
import Ericksen.PolarTransverseJetRecovery
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- On the physical half-cap, the common similarity upgrades the horizontal
two-jets of any collection of director components closed under spin to all
ordered axial and mixed derivatives. The multiplier depends only on the spin. -/
theorem pole_physical_horizontal_transport {I : Type*} {d c q U ω S e}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U ω S)
    (H : PoleMatchedDevelopment g) (z : poleSide e) (sm : poleSideRadius z ≤ 1/2) (i : Fin 3)
    (ix : I → Fin 3) (next : I → I) (s : I → ℝ)
    (spin : ∀ t (v : V), ![-ω*v 1,ω*v 0,0] (ix t)=s t*v (ix (next t)))
    (hs : ∀ t, |s t|≤1+|ω|) (B : ℝ) (pB : 0≤B) :
    let x := (g.frame (poleUnitLabel z.val)).chart.base.coords
    let r := poleSideRadius z
    let F := fun t y => poleDirector (g.frame (poleUnitLabel z.val)) i y (ix t)
    (∀ t, |F t x|≤B) → (∀ t (a : Fin 2), |poleJetD r a.castSucc (F t) x|≤B) →
    (∀ t (a b : Fin 2), |poleJetD r a.castSucc (poleJetD r b.castSucc (F t)) x|≤B) →
    ∀ t, PoleScalarJet r x (F t) ((1+12*(1+|ω|))^2*(1+6*(1+|ω|))*B) := by
  intro x r F val first second
  have pr : 0<r := Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
  have mark : x=cyl r z.val.val.2 (Real.cos z.val.val.1) := by
    rw [show x=tubeLogPosition (poleUnitLabel z.val) from g.mark _]
    change cyl (Real.exp (Real.log r)) z.val.val.2 (Real.cos z.val.val.1) = cyl r z.val.val.2 (Real.cos z.val.val.1)
    rw [Real.exp_log pr]
  obtain ⟨v,jets⟩ := pole_orbit_coeff_bounds pr (Real.abs_cos_le_one z.val.val.1) ω z.val.val.2
  apply pole_transport_horizontal_jets (x:=x) (F:=F) (c:=fun j => ⇑(poleOrbitCoeff ω r j)) (K:=1+|ω|) (by positivity) pB
    (fun t => contDiffAt_pi.mp (pole_director_two pos inj _ i) (ix t)) (fun j => (poleOrbitCoeff ω r j).differentiableAt)
    _ _ _ hs (pole_component_orbit_law pos inj g H _ i pr ix next s spin) val first second
  · change 1/2 ≤ |poleOrbitCoeff ω r 2 x|
    rw [mark]; exact pole_half_cap_height _ sm
  · rw [mark]; exact v
  · rw [mark]; exact jets

/-- Raw scaled horizontal Hessians of the physical signed directors, with the
anisotropic derivatives in any horizontal pair, follow from physical matching alone. -/
theorem pole_horizontal_hessian_bound {d c q U ω S e}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U ω S)
    (H : PoleMatchedDevelopment g) :
    ∃ A : ℝ,0≤A ∧ ∀ z : poleSide e,poleSideRadius z ≤ 1/2 →
      let f := g.frame (poleUnitLabel z.val)
      ∀ i v (a b : Fin 2), |poleJetD (poleSideRadius z) a.castSucc
        (poleJetD (poleSideRadius z) b.castSucc (fun y => poleDirector f i y v)) f.chart.base.coords|≤A := by
  obtain ⟨A,pA,hh⟩ := pole_raw_director_hessian (e:=e) pos inj g H
  refine ⟨A,pA,?_⟩
  intro z sm f i v a b
  rw [pole_scaled_second (contDiffAt_pi.mp (pole_director_two pos inj f i) v)]
  have pr : 0 < poleSideRadius z := Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
  have h (a : Fin 2) : poleStep (poleSideRadius z) a.castSucc=poleSideRadius z := by fin_cases a <;> rfl
  rw [h,h,←pow_two,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact hh z sm i a.castSucc b.castSucc v

/-- All components of all signed directors have bounded anisotropic two-jets on
the full half-cap. Mixed Hessians cost one radial factor and axial Hessians cost none. -/
theorem pole_raw_two_jets {d c q U ω S e}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U ω S)
    (H : PoleMatchedDevelopment g) :
    ∃ A : ℝ,0≤A ∧ ∀ z : poleSide e,poleSideRadius z ≤ 1/2 →
      let f := g.frame (poleUnitLabel z.val)
      ∀ i v, PoleScalarJet (poleSideRadius z) f.chart.base.coords (fun y => poleDirector f i y v) A := by
  obtain ⟨J,pJ,hJ⟩ := pole_horizontal_hessian_bound (e:=e) pos inj g H
  obtain ⟨B,pB,hB⟩ := pole_all_shell_stress_partials (e:=e) pos inj g H
  let A := 1+3*B+J
  have pA : 0≤A := by dsimp [A]; positivity
  refine ⟨(1+12*(1+|ω|))^2*(1+6*(1+|ω|))*A,by positivity,?_⟩
  intro z sm f i
  let next : Fin 3 → Fin 3 := ![1,0,2]
  let rate : Fin 3 → ℝ := ![-ω,ω,0]
  apply pole_physical_horizontal_transport pos inj g H z sm i id next rate
  · intro t v; fin_cases t <;> simp [next,rate]
  · intro t; fin_cases t <;> simp [rate]
    linarith [abs_nonneg ω]
  · exact pA
  · intro t
    exact (pole_ruler_entry_le_one (pole_director_germ pos inj f).self_of_nhds.1 i t).trans (by dsimp [A];linarith)
  · intro v a
    let r := poleSideRadius z
    have pr : 0<r := Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
    have p := pole_director_rate_bound pos inj f i (basisVector a.castSucc) pr.le (fun n b => by
      rw [show f.chart.base.coords=_ from g.mark (poleUnitLabel z.val)];exact (hB z sm i n b).1 a.castSucc) v
    have eq := Tilt.dir_comp (fun _ => basisVector a.castSucc) _ (pole_director_differentiable pos inj f i) v
    change fderiv ℝ (poleDirector f i) _ _ v = partialD a.castSucc (fun y => poleDirector f i y v) f.chart.base.coords at eq
    rw [eq] at p
    have step : poleStep r a.castSucc=r := by fin_cases a <;> rfl
    change |poleStep r a.castSucc * partialD a.castSucc _ _| ≤ A
    rw [step,abs_mul,abs_of_pos pr]; exact p.trans (by dsimp [A]; linarith)
  · intro t a b; exact (hJ z sm i t a b).trans (by dsimp [A]; linarith)

end
end Ericksen.Plane.Dilation
