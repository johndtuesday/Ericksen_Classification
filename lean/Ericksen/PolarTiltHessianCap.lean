import Ericksen.PolarPhysicalHorizontalJets
namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The remaining horizontal tilt estimate uses the two components of the
aligned director and only the three symmetric pairs of horizontal directions. -/
def PoleHorizontalTiltHessian {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) (e : ℝ) (i : Fin 3) : Prop :=
  ∃ u : ℝ, 0<u ∧ ∃ A : ℝ,0≤A ∧ ∀ z : poleSide e, poleSideRadius z≤u →
    let f := g.frame (poleUnitLabel z.val)
    ∀ v a b : Fin 2, a≤b → poleSideRadius z *
      |partialD a.castSucc (partialD b.castSucc (fun y => poleDirector f i y v.castSucc)) f.chart.base.coords| ≤ A

/-- The six horizontal tilt Hessian estimates suffice for the full two-jet of
every director at the correct order. All base values and first derivatives, raw
second derivatives, and axial transport come from the physical hypotheses. -/
theorem pole_sharp_orders_from_horizontal_tilt {d c q U ω S e s δ B i}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U ω S)
    (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e) (L : PoleIsolatedLabel g e i s δ B)
    (tilt : PoleHorizontalTiltHessian g e i) :
    ∃ u : ℝ,0<u ∧ PoleDirectorOrders (poleJetFrame (e:=e) g u) (fun t => poleSideRadius t.val) i := by
  obtain ⟨u,pu,A,pA,second⟩ := tilt
  obtain ⟨v,pv,vs,D,pD,data⟩ := pole_developed_director_rates pos inj g H E L
  obtain ⟨J,pJ,raw⟩ := pole_raw_two_jets (e:=e) pos inj g H
  let w := min u v
  refine ⟨w,lt_min pu pv,pole_director_orders_of_aligned pos inj ?_ ?_⟩
  · intro j a
    refine ⟨J,pJ,fun t => ?_⟩
    simpa only [pow_zero,mul_one] using raw t.val (t.property.trans ((min_le_right ..).trans (vs.trans L.small))) j a
  · intro h
    let C := D+A
    let O := (1+12*(1+|ω|))^2*(1+6*(1+|ω|))
    have pC : 0≤C := add_nonneg pD pA
    have pO : 0≤O := by dsimp [O]; positivity
    refine ⟨O*C,mul_nonneg pO pC,fun t => ?_⟩
    let z := t.val
    let f := g.frame (poleUnitLabel z.val)
    let r := poleSideRadius z
    let x := f.chart.base.coords
    have pr : 0<r := Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
    have tv : r≤v := t.property.trans (min_le_right ..)
    have tu : r≤u := t.property.trans (min_le_left ..)
    have dd := data z tv
    let next : Fin 2 → Fin 2 := ![1,0]
    let rate : Fin 2 → ℝ := ![-ω,ω]
    have step (a : Fin 2) : poleStep r a.castSucc=r := by fin_cases a <;> rfl
    have full : ∀ j : Fin 2, PoleScalarJet r x (fun y => poleDirector f i y j.castSucc) (O*(C*r)) := by
      apply pole_physical_horizontal_transport pos inj g H z (tv.trans (vs.trans L.small)) i Fin.castSucc next rate
      · intro t v; fin_cases t <;> simp [next,rate]
      · intro t;fin_cases t <;> simp [rate]
      · exact mul_nonneg pC pr.le
      · intro j
        exact (dd.tilt j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pA) pr.le)
      · intro j a
        have eq := Tilt.dir_comp (fun _ => basisVector a.castSucc) _ (pole_director_differentiable pos inj f i) j.castSucc
        change fderiv ℝ (poleDirector f i) x _ j.castSucc = partialD a.castSucc (fun y => poleDirector f i y j.castSucc) x at eq
        change |poleStep r a.castSucc*partialD a.castSucc _ x|≤C*r
        rw [step,abs_mul,abs_of_pos pr,←eq,mul_comm C]
        exact mul_le_mul_of_nonneg_left ((dd.selected _ _).trans (le_add_of_nonneg_right pA)) pr.le
      · intro j a b
        let F := fun y => poleDirector f i y j.castSucc
        have hreg : ContDiffAt ℝ 2 F x := contDiffAt_pi.mp (pole_director_two pos inj f i) _
        have ord (a b : Fin 2) (ab : a≤b) : |poleJetD r a.castSucc (poleJetD r b.castSucc F) x|≤C*r := by
          rw [pole_scaled_second hreg,step,step,abs_mul,abs_of_nonneg (mul_nonneg pr.le pr.le),mul_assoc,mul_comm C]
          exact mul_le_mul_of_nonneg_left ((second z tu j a b ab).trans (le_add_of_nonneg_left pD)) pr.le
        rcases le_total a b with ab|ba
        · exact ord a b ab
        · rw [pole_scaled_swap hreg]; exact ord b a ba
    simpa only [pow_one,mul_assoc] using full h

/-- Conversely, the order-one two-jet of the aligned horizontal tilt gives
the six weighted Cartesian estimates, with one bound for both components. -/
theorem pole_tilt_hessian_of_orders {d c q U ω S e i} (g : DevelopedPolarFamily d c q U ω S)
    (data : ∃ u : ℝ,0<u ∧ PoleDirectorOrders (poleJetFrame (e:=e) g u) (fun t => poleSideRadius t.val) i) :
    PoleHorizontalTiltHessian g e i := by
  obtain ⟨u,pu,h⟩ := data
  choose A _ rates using h.2.1
  obtain ⟨M,pM,maj⟩ := pole_finite_majorant A
  refine ⟨u,pu,M,pM,?_⟩
  intro z hz f v a b _
  let t := (⟨z,hz⟩ : {z : poleSide e // poleSideRadius z ≤ u})
  let r := poleSideRadius z
  have pr : 0<r := Real.sin_pos_of_pos_of_lt_pi z.val.property.1.1 z.val.property.1.2
  have h := rates v t
  have h2 := h.2.2.2 a.castSucc b.castSucc
  have step (j : Fin 2) : poleStep r j.castSucc=r := by fin_cases j <;> rfl
  rw [pole_scaled_second h.1] at h2
  change |poleStep r a.castSucc * poleStep r b.castSucc * partialD a.castSucc (partialD b.castSucc
    (fun y => poleDirector f i y v.castSucc)) f.chart.base.coords| ≤ A v * r^1 at h2
  rw [step,step,abs_mul,abs_of_nonneg (mul_nonneg pr.le pr.le),mul_assoc,pow_one,mul_comm (A v)] at h2
  exact (le_of_mul_le_mul_left h2 pr).trans (maj v)

/-- The fifteen residual second partials in the preceding release follow from
six first-power-weighted horizontal second partials of the aligned director. -/
theorem pole_residual_jets_of_tilt_hessian {d c q U ω S e s δ B i}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U ω S)
    (H : PoleMatchedDevelopment g) (E : PoleVerifiedPhaseBounds g e) (L : PoleIsolatedLabel g e i s δ B)
    (tilt : PoleHorizontalTiltHessian g e i) :
    ∃ u : ℝ, 0<u ∧ ∃ A : ℝ, 0≤A ∧ ∀ z : poleSide e,poleSideRadius z≤u →
      let f := g.frame (poleUnitLabel z.val)
      ∀ j k, j≠i → k≠i → j≠k → PolarRemainderJetBound (poleAngleRemainder f i j k) f.chart.base.coords A :=
  pole_cap_jets_from_directors pos inj g H L (pole_sharp_orders_from_horizontal_tilt pos inj g H E L tilt)

end
end Ericksen.Plane.Dilation
