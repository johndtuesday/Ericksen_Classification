import Ericksen.MaterialRoundRetraction
import Ericksen.MaterialSmallCircles
import Ericksen.MaterialGermSeed

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility ScrewExterior AmbientGerm
open scoped unitInterval

/-- Any off-axis spherical path with a continuous orthonormal frame is
lifted from a single realized forward germ. The proof constructs the compact
off-axis band, small circle radius, acceleration bound and initial annular
data. No finite subdivision or germ on a whole initial loop is assumed. -/
theorem material_framed_path {d} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) {ρ : ℝ} (pρ : 0<ρ) (E : I → Mat)
    (ce : ∀ i,Continuous fun t=>E t i) (ort : ∀ t,(E t).transpose*(E t)=1)
    (p : C(I,V)) (mark : ∀ t,p t=c.sourceCenter+ρ • E t 0)
    (axis : ∀ t,c.material.rotation (p t-c.sourceCenter)≠0)
    (old : V → V) (seed : materialRealizedAt d c old (p 0)) :
    ∃ L : C(I,AmbientGerm (id : V → V)),L 0=sheet old (p 0) ∧
      ∀ t,(L t).base=p t ∧ materialRealizedGerm d c (L t) := by
  let D := range (fun t : I=>p t-c.sourceCenter)
  have compact : IsCompact D := isCompact_range (p.continuous.sub continuous_const)
  obtain ⟨δ,pδ,tube⟩ := compact.exists_cthickening_subset_open
    (isOpen_ne_fun c.material.rotation.continuous continuous_const)
    (show D⊆{x | c.material.rotation x≠0} by rintro _ ⟨t,rfl⟩;exact axis t)
  obtain ⟨ε,pε,seedBall⟩ := Metric.mem_nhds_iff.mp (material_seed_neighborhood pos inj seed)
  let R:=min ρ (min δ ε)/4
  have pR : 0<R := div_pos (lt_min pρ (lt_min pδ pε)) (by norm_num)
  have lρ : R≤ρ := by dsimp [R];linarith [min_le_left ρ (min δ ε)]
  have lδ : 2*R<δ := by dsimp [R];linarith [(min_le_right ρ (min δ ε)).trans (min_le_left ..)]
  have lε : 2*R<ε := by dsimp [R];linarith [(min_le_right ρ (min δ ε)).trans (min_le_right ..)]
  let k:=R/ρ;let h:=Real.sqrt (1-k^2)
  have pk : 0<k := div_pos pR pρ
  have lk : k≤1 := (div_le_one pρ).mpr lρ
  have un : k^2+h^2=1 := by rw [show h^2=1-k^2 from Real.sq_sqrt (by nlinarith [mul_nonneg pk.le (sub_nonneg.mpr lk)])];ring
  have rate : ρ*k=R := by dsimp [k];field_simp
  let P t:=materialTiltedPlane c.sourceCenter ρ R k h (E t) (ort t) un
  have laws t:=material_tilted_normal c.sourceCenter ρ R k h (E t) (ort t) un rate
  have hit t : roundParam (P t) R 0=p t := (laws t).1.trans (mark t).symm
  have near (t : I) (s : ℝ) : dist (roundParam (P t) R s) (p t)≤2*R :=
    hit t ▸ material_round_diameter (P t) pR s
  let b : MaterialCircleBand := { c with
    band := cthickening δ D
    compact_band := compact.cthickening
    off_axis := fun _ hx=>tube hx
    accelerationBound := 1/R }
  have inBand t s : roundParam (P t) R s-b.sourceCenter∈b.band := by
    apply mem_cthickening_of_dist_le _ (p t-c.sourceCenter) _ D (mem_range_self t)
    change dist (roundParam (P t) R s-c.sourceCenter) (p t-c.sourceCenter)≤δ
    simpa only [dist_sub_right] using (near t s).trans lδ.le
  have cu : Continuous fun t=>(P t).u := ((ce 0).const_smul k).add ((ce 1).const_smul (-h))
  have co : Continuous fun t=>(P t).origin := (continuous_const.add ((ce 0).const_smul ρ)).sub (cu.const_smul R)
  let S:=materialRoundSweep b P R pR co cu (ce 2) (fun t=>(laws t).2.1) (fun t=>(laws t).2.2) inBand le_rfl
  have actual x (hx : x∈range (S.loop 0).point) : materialRealizedAt d b old x := by
    obtain ⟨s,rfl⟩ := hx
    exact seedBall ((near 0 s).trans_lt lε)
  have spans t : p t∈range (S.loop t).point := ⟨0,hit t⟩
  obtain ⟨L,_,first,_,all,_⟩ := material_tracked_sweep pos inj S old actual p spans
  exact ⟨L,first,all⟩

end
end Ericksen.Plane.Dilation
