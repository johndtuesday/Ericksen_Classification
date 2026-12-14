import Ericksen.PolarDirectorJetOrders

namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Topology Local Cartesian Phase Frame Matrix CylinderModes
variable {T : Type*}

/-- Number of horizontal differentiations contributed by one Cartesian index. -/
def poleHorizontalCount (a : Fin 3) : ℕ := if a=2 then 0 else 1

/-- Remove the frozen weights exactly when the two-jet has one power of the
positive radius for each horizontal differentiation. -/
theorem pole_order_unweight {r : T → ℝ} {x : T → V} {F : T → V → ℝ} (pr : ∀ t,0<r t)
    (a b : Fin 3) (h : PoleJetOrder r x (poleHorizontalCount a+poleHorizontalCount b) F) :
    ∃ A : ℝ, 0≤A ∧ ∀ t, |partialD a (partialD b (F t)) (x t)| ≤ A := by
  obtain ⟨A,hA,h⟩ := h; refine ⟨A,hA,fun t => ?_⟩
  have w (j : Fin 3) : poleStep (r t) j = (r t)^poleHorizontalCount j := by
    by_cases hj : j=2 <;> simp [poleHorizontalCount,poleStep,hj]
  have v := (h t).2.2.2 a b
  rw [pole_scaled_second (h t).1,w,w,←pow_add,abs_mul,abs_of_pos (pow_pos (pr t) _),mul_comm A] at v
  exact le_of_mul_le_mul_left v (pow_pos (pr t) _)

/-- On a family of marked physical charts the director orders give a common
unscaled bound for the fifteen Cartesian Hessian entries of the residual. -/
theorem pole_jets_from_director_orders {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {f : T → BasedFrame d} {r : T → ℝ} (pr : ∀ t,0<r t) (r1 : ∀ t,r t≤1)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) (h : PoleDirectorOrders f r i)
    (floor : ∀ t,1/2 ≤ horizontalLengthSq (poleDirector (f t) j (f t).chart.base.coords)) :
    ∃ A : ℝ, 0≤A ∧ ∀ t, PolarRemainderJetBound (poleAngleRemainder (f t) i j k) (f t).chart.base.coords A := by
  let R := fun (n b : Fin 3) t y => poleAngleRemainder (f t) i j k y n b
  have entries (n b : Fin 3) : PoleJetOrder r (fun t => (f t).chart.base.coords)
      (poleHorizontalCount n + poleHorizontalCount b) (R n b) := by
    have hh := pole_horizontal_jet_order pos inj ij ik jk h floor
    have mx := pole_mixed_jet_orders pos inj ij ik jk h
    have zz := pole_order_lower (pole_axial_jet_order pos inj ij ik jk h) (by decide : 0≤2) (fun t => (pr t).le) r1
    fin_cases n <;> fin_cases b
    · exact hh 0 0
    · exact hh 0 1
    · exact (mx 0).1
    · exact hh 1 0
    · exact hh 1 1
    · exact (mx 1).1
    · exact (mx 0).2
    · exact (mx 1).2
    · exact zz
  have read (v : Fin 3 × Fin 3 × Fin 3) : ∃ A : ℝ, (v.1=2 ↔ v.2.1=2) →
      ∀ t, |partialD v.1 (partialD v.2.2 (R v.2.1 v.2.2 t)) (f t).chart.base.coords|≤A := by
    by_cases eq : v.1=2 ↔ v.2.1=2
    · have cnt : poleHorizontalCount v.1=poleHorizontalCount v.2.1 := by simp [poleHorizontalCount,eq]
      obtain ⟨A,hA,h⟩ := pole_order_unweight pr v.1 v.2.2 (by rw [cnt]; exact entries v.2.1 v.2.2 : PoleJetOrder r (fun t => (f t).chart.base.coords) _ (R v.2.1 v.2.2))
      exact ⟨A,fun _ => h⟩
    · exact ⟨0,fun q => (eq q).elim⟩
  choose C cap using read
  obtain ⟨A,hA,maj⟩ := pole_finite_majorant C
  refine ⟨A,hA,?_⟩
  intro t a n eq b
  exact (cap (a,n,b) eq t).trans (maj (a,n,b))

/-- Actual shell frames indexed by all lifted marks in a chosen subcap. -/
def poleJetFrame {d c q U ω S e} (g : DevelopedPolarFamily d c q U ω S) (u : ℝ)
    (t : {z : poleSide e // poleSideRadius z ≤ u}) : BasedFrame d := g.frame (poleUnitLabel t.val.val)

/-- The finite-label estimates yield one positive radius and one constant
for both transverse choices, uniformly in lifted longitude. -/
theorem pole_cap_jets_from_directors {d c q U ω S e s δ B i}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (g : DevelopedPolarFamily d c q U ω S)
    (H : PoleMatchedDevelopment g) (L : PoleIsolatedLabel g e i s δ B)
    (data : ∃ u : ℝ, 0<u ∧ PoleDirectorOrders (poleJetFrame (e:=e) g u) (fun t => poleSideRadius t.val) i) :
    ∃ u : ℝ, 0<u ∧ ∃ A : ℝ, 0≤A ∧ ∀ z : poleSide e, poleSideRadius z ≤ u →
      let f := g.frame (poleUnitLabel z.val)
      ∀ j k, j≠i → k≠i → j≠k → PolarRemainderJetBound (poleAngleRemainder f i j k) f.chart.base.coords A := by
  obtain ⟨u,pu,data⟩ := data
  obtain ⟨v,pv,_,floor⟩ := pole_horizontal_length_floor pos inj g H L
  let M := {z : poleSide e // poleSideRadius z ≤ min u v}
  let f := poleJetFrame (e:=e) g (min u v)
  let r := fun t : M => poleSideRadius t.val
  let restrict := fun t : M => (⟨t.val,t.property.trans (min_le_left ..)⟩ : {z : poleSide e // poleSideRadius z ≤ u})
  have pull {p : ℕ} {F : _ → V → ℝ} (v : PoleJetOrder (fun t => poleSideRadius t.val)
      (fun t => (poleJetFrame (e:=e) g u t).chart.base.coords) p F) :
      PoleJetOrder r (fun t => (f t).chart.base.coords) p (fun t => F (restrict t)) := by
    obtain ⟨A,pA,h⟩ := v; exact ⟨A,pA,fun t => h (restrict t)⟩
  have hd : PoleDirectorOrders f r i := ⟨fun j a => pull (data.1 j a),fun a => pull (data.2.1 a),fun j hj => pull (data.2.2 j hj)⟩
  have one (jk : Fin 3 × Fin 3) : ∃ A : ℝ, ∀ t : M, jk.1≠i → jk.2≠i → jk.1≠jk.2 →
      PolarRemainderJetBound (poleAngleRemainder (f t) i jk.1 jk.2) (f t).chart.base.coords A := by
    by_cases hi : jk.1≠i ∧ jk.2≠i ∧ jk.1≠jk.2
    · obtain ⟨A,_,hA⟩ := pole_jets_from_director_orders pos inj
        (fun t : M => Real.sin_pos_of_pos_of_lt_pi t.val.val.property.1.1 t.val.val.property.1.2)
        (fun t : M => Real.sin_le_one _) hi.1.symm hi.2.1.symm hi.2.2 hd
        (fun t => (by norm_num : (1:ℝ)/2≤3/4).trans (floor t.val (t.property.trans (min_le_right ..)) jk.1 hi.1))
      exact ⟨A,fun t _ _ _ => hA t⟩
    · exact ⟨0,fun _ h1 h2 h3 => (hi ⟨h1,h2,h3⟩).elim⟩
  choose C hC using one
  obtain ⟨A,pA,maj⟩ := pole_finite_majorant C
  refine ⟨min u v,lt_min pu pv,A,pA,?_⟩
  intro z hz frame j k hj hk hjk a n eq b
  exact (hC (j,k) ⟨z,hz⟩ hj hk hjk a n eq b).trans (maj (j,k))

end
end Ericksen.Plane.Dilation
