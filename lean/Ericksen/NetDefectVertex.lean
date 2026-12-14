import Ericksen.NetSparseDerivatives
import Ericksen.NetPhysicalSlice
import Ericksen.NetConeDilation
namespace Ericksen.OneTwist
open Set Filter Topology Matrix MvPolynomial Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The cubic and the ambient net ideal laws isolate the origin for the three
linear defects. This treats all three missing-pair labels explicitly. -/
theorem net_defect_vertex {I : Ideal (MvPolynomial (Fin 9) ℂ)} (law : netIdealLaws I)
    {x : Fin 9 → ℂ} (hx : x ∈ zeroLocus I)
    (hX : x 3+x 5=0) (hY : x 1+x 4=0) (hZ : x 0+x 2=0) : x=0 := by
  have cubic : netConeCubic x=0 := by simpa [netConeCubic] using hx _ law.1
  have pairs := net_zero_defect_pair cubic hX hY hZ
  let p := x 0; let r := x 1; let v := x 5
  let a := x 6; let b := x 7; let c := x 8
  have repr : x=netDefectPoint p r v a b c := net_defect_point_eq hX hY hZ
  have mem : netDefectPoint p r v a b c ∈ zeroLocus I := repr ▸ hx
  obtain ⟨form₀,form₁,form₂⟩ := net_three_slice_forms (net_defect_readings_zero law mem)
  have vanish : p=0 ∧ r=0 ∧ v=0 ∧ a=0 ∧ b=0 ∧ c=0 := by
    by_cases hp : p=0
    · obtain ⟨ha,hb,hc⟩ := net_slice_sparse_values (form₀ hp)
      rcases net_slice_one_pair (form₀ hp) with hr | hv
      · have c0 : c=0 := pow_eq_zero (n:=2) (by rw [hr] at hc; linear_combination hc/2)
        have eq : netDefectPoint p r v a b c=netSparsePlane 2 ![v,b,0,0] := by
          rw [hp,hr,ha,c0]; simp [netSparsePlane,netDefectPoint]
        obtain ⟨hv,hb⟩ := net_sparse_mark_zero law 2 (eq ▸ mem)
        exact ⟨hp,hr,hv,ha,hb,c0⟩
      · have b0 : b=0 := pow_eq_zero (n:=2) (by rw [hv] at hb; linear_combination hb/2)
        have eq : netDefectPoint p r v a b c=netSparsePlane 1 ![r,c,0,0] := by
          rw [hp,hv,ha,b0]; simp [netSparsePlane,netDefectPoint]
        obtain ⟨hr,hc⟩ := net_sparse_mark_zero law 1 (eq ▸ mem)
        exact ⟨hp,hr,hv,ha,b0,hc⟩
    · have ij : r=0 ∧ v=0 := by
        rcases pairs with z|z|z
        · exact (hp z.1).elim
        · have q := (net_slice_one_pair (form₁ z.1)).resolve_left hp
          exact ⟨z.1,(mul_eq_zero.mp q).resolve_left Complex.I_ne_zero⟩
        · exact ⟨(net_slice_one_pair (form₂ z.2)).resolve_left hp,z.2⟩
      obtain ⟨hr,hv⟩ := ij
      obtain ⟨hc,hb,_⟩ := net_slice_sparse_values (form₁ hr)
      have c0 := (mul_eq_zero.mp hc).resolve_left Complex.I_ne_zero
      have b0 : b=0 := pow_eq_zero (n:=2) (by rw [hv] at hb; linear_combination hb/2)
      have eq : netDefectPoint p r v a b c=netSparsePlane 0 ![p,a,0,0] := by
        rw [hr,hv,b0,c0]; simp [netSparsePlane,netDefectPoint]
      obtain ⟨h0,ha⟩ := net_sparse_mark_zero law 0 (eq ▸ mem)
      exact ⟨h0,hr,hv,ha,b0,c0⟩
  obtain ⟨hp,hr,hv,ha,hb,hc⟩ := vanish
  rw [repr,hp,hr,hv,ha,hb,hc]; funext i; fin_cases i <;> simp [netDefectPoint]

/-- On an open neighborhood of the base point of the given physical net,
the complex patch cone intersects the joint zero set of X,Y,Z in exactly the origin. -/
theorem physical_net_defect_vertex {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0 < netRatio (fun i => (d i)⁻¹)) :
    let ρ := netRatio (fun i => (d i)⁻¹)
    let e := normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let B := normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let S := netNineState e B
    ∃ U : Set V, IsOpen U ∧ F.base.coords ∈ U ∧ follows U S e netEvolutionFields ∧
      {x ∈ netPatchCone U S | x 3+x 5=0 ∧ x 1+x 4=0 ∧ x 0+x 2=0} = {0} := by
  intro ρ e B S
  obtain ⟨U,op,mem,follow,law⟩ := physical_net_ideal_laws pos inj net ord
  refine ⟨U,op,mem,follow,?_⟩
  ext x
  constructor
  · rintro ⟨inside,hX,hY,hZ⟩
    exact net_defect_vertex law (zeroLocus_vanishingIdeal_le _ inside) hX hY hZ
  · rintro (rfl : x=0)
    exact ⟨net_patch_vertex ⟨_,mem⟩ S,by simp⟩
end
end Ericksen.OneTwist
