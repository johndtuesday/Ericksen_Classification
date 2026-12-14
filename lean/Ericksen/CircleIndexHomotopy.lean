import Ericksen.CircleIndexCalculus


namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology

local notation "UnitRim" => (Metric.sphere (0:ℂ) 1)

/-- Positive unit circle as a point of the compact parameter space. -/
def windingMark (t : ℝ) : UnitRim := ⟨circleMap 0 1 t,circleMap_mem_sphere _ zero_le_one _⟩

/-- Compactness of the entire parameter fiber gives one neighborhood on
which both pointwise quotients admit a principal argument. -/
theorem compact_family_slit {X K : Type*} [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K]
    (H : X × K → ℂ) (cH : Continuous H) (nz : ∀ p,H p≠0) (x : X) :
    ∀ᶠ y in 𝓝 x,∀ z,H (y,z)/H (x,z)∈Complex.slitPlane ∧ H (x,z)/H (y,z)∈Complex.slitPlane := by
  let fixed (p : X × K) := H (x,p.2)
  have cf : Continuous fixed:=cH.comp (continuous_const.prodMk continuous_snd)
  let good : Set (X × K) := {p | H p/fixed p∈Complex.slitPlane ∧ fixed p/H p∈Complex.slitPlane}
  have op : IsOpen good := (Complex.isOpen_slitPlane.preimage (cH.div cf (fun p=>nz _))).inter
    (Complex.isOpen_slitPlane.preimage (cf.div cH nz))
  have cl := isClosedMap_fst_of_compactSpace _ op.isClosed_compl
  have atx : x ∈ (Prod.fst '' goodᶜ)ᶜ := by
    rintro ⟨⟨y,z⟩,bad,rfl⟩
    apply bad
    simp [good,fixed,div_self (nz _),Complex.one_mem_slitPlane]
  filter_upwards [cl.isOpen_compl.mem_nhds atx] with y hy
  have pair (z : K) : (y,z)∈good := by
    apply Classical.byContradiction; intro bad
    exact hy ⟨(y,z),bad,rfl⟩
  exact pair

/-- Winding is invariant along any continuous family of nonvanishing loops
indexed by a preconnected space. No lift for the whole family is assumed. -/
theorem circle_index_family {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (H : X × UnitRim → ℂ) (cH : Continuous H) (nz : ∀ p,H p≠0) (a b : X) (k : ℤ)
    (start : hasCircleIndex (fun t=>H (a,windingMark t)) k) :
    hasCircleIndex (fun t=>H (b,windingMark t)) k := by
  letI : CompactSpace UnitRim := Metric.sphere.compactSpace _ _
  let loop (x : X) (t : ℝ) := H (x,windingMark t)
  let P (x : X) := hasCircleIndex (loop x) k
  have reg (x : X) : Continuous (loop x):=cH.comp (continuous_const.prodMk ((continuous_circleMap 0 1).subtype_mk _))
  have per (x : X) : Function.Periodic (loop x) (2*Real.pi) :=
    fun t=>congrArg (fun z=>H (x,z)) (Subtype.ext (periodic_circleMap 0 1 t))
  have localEq (x : X) : ∀ᶠ y in 𝓝 x,P x ↔ P y := by
    filter_upwards [compact_family_slit H cH nz x] with y pair
    exact ⟨fun h=>circle_index_transfer h (reg y) (per y) (fun t=>(pair _).1),
      fun h=>circle_index_transfer h (reg x) (per x) (fun t=>(pair _).2)⟩
  have loc : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq _).mpr (fun x=>
    (localEq x).mono fun _ h=>propext h.symm)
  exact Eq.mp (loc.apply_eq_of_preconnectedSpace a b) start

/-- A continuous complex field, nonzero on the closed unit disk, has zero
winding on its boundary. Continuity outside the disk is unnecessary. -/
theorem disk_boundary_index_zero (F : ℂ → ℂ) (cont : ContinuousOn F (Metric.closedBall 0 1))
    (nz : ∀ z,‖z‖≤1 → F z≠0) : hasCircleIndex (fun t=>F (circleMap 0 1 t)) 0 := by
  let rad (p : unitInterval × UnitRim) : ℂ := (p.1.val:ℂ)*p.2
  have cr : Continuous rad:= (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)
  have bound (p : unitInterval × UnitRim) : ‖rad p‖≤1 := by
    have hz : ‖(p.2:ℂ)‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.2.property
    simp [rad,norm_mul,hz,abs_of_nonneg p.1.property.1,p.1.property.2]
  have restricted : Continuous (fun p=>F (rad p)) := cont.comp_continuous cr (fun p=>by
    simpa [Metric.mem_closedBall] using bound p)
  have h:=circle_index_family (fun p=>F (rad p)) restricted (fun p=>nz _ (bound p)) 0 1 (0:ℤ)
    (by simpa [rad] using circle_index_constant (F 0) (nz 0 (by simp)))
  simpa [rad,windingMark] using h

end
end Ericksen.Plane.Dilation
