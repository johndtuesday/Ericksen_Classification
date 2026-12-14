import Ericksen.Statement
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

namespace Ericksen.Local
noncomputable section
open Set Filter Topology

private def asCLM (L : Mat) : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i => ∑ j, L i j • (ContinuousLinearMap.proj j : V →L[ℝ] ℝ)

private theorem asCLM_apply (L : Mat) (v : V) : asCLM L v = L.mulVec v := by
  ext i
  simp [asCLM, Matrix.mulVec, dotProduct, ContinuousLinearMap.sum_apply]

theorem gradientOnAffine (c : Chart) (L : Mat) (b : V) {N : Set V} (hN : IsOpen N)
    (h : ∀ x ∈ N, (c.place ⟨x⟩).coords = L.mulVec x + b) {x : V} (hx : x ∈ N) :
    gradient c.place x = L := by
  have he : (fun t : V => (c.place ⟨t⟩).coords) =ᶠ[𝓝 x] fun t => asCLM L t + b :=
    Filter.mem_of_superset (hN.mem_nhds hx) fun t ht => (h t ht).trans (by simp only [asCLM_apply])
  have hd := ((asCLM L).hasFDerivAt (x := x)).add_const b
  ext i j
  unfold gradient
  rw [he.fderiv_eq, hd.fderiv, asCLM_apply]
  simp [Matrix.mulVec, dotProduct, basisVector]

private theorem divLocallyConstant (T : V → Mat) (S : Mat) {x : V}
    (h : T =ᶠ[𝓝 x] fun _ => S) : divergence T x = 0 := by
  funext i
  change (∑ j, fderiv ℝ (fun y => T y i j) x (basisVector j)) = 0
  apply Finset.sum_eq_zero
  intro j _
  have he : (fun y => T y i j) =ᶠ[𝓝 x] fun _ => S i j := h.mono fun _ hk => congrArg (fun (A : Mat) => A i j) hk
  rw [he.fderiv_eq, fderiv_const]
  rfl

theorem affineCompressible (c : Chart) (h : affinePositive c) : compressible c := by
  obtain ⟨L, b, _, N, hN, hbase, hU, hχ⟩ := h
  have hg := fun x hx => gradientOnAffine c L b hN hχ (x := x) hx
  intro Ω W _ hΩ _
  refine ⟨N, hN, hbase, hU, ?_⟩
  intro x hx
  constructor
  · rwa [hg x hx, ← hg _ hbase]
  · apply divLocallyConstant (nominal c W) (nominal c W x)
    exact Filter.mem_of_superset (hN.mem_nhds hx) fun y hy => by change nominal c W y = nominal c W x; unfold nominal; rw [hg y hy, hg x hx]

theorem affineIncompressible (c : Chart) (L : Mat) (b : V) (hdet : L.det = 1)
    (h : near c.source c.base.coords fun x => (c.place ⟨x⟩).coords = L.mulVec x + b) :
    incompressible c := by
  obtain ⟨N,hN,hbase,hU,hχ⟩ := h
  have hg := fun x hx => gradientOnAffine c L b hN hχ (x := x) hx
  constructor
  · exact ⟨N,hN,hbase,hU,fun x hx => (congrArg Matrix.det (hg x hx)).trans hdet⟩
  intro Ω W _ hΩ _
  let y₀ := (c.place c.base).coords
  have hy : y₀ ∈ c.target := c.mapsTo _ c.hasBase
  have hc : ContinuousAt (fun y : V => (c.inverse ⟨y⟩).coords) y₀ :=
    (c.smoothInverse.continuousOn.continuousAt (c.openTarget.mem_nhds hy))
  have hx : (c.inverse ⟨y₀⟩).coords ∈ N := by
    change (c.inverse (c.place c.base)).coords ∈ N
    rw [c.leftInv _ c.hasBase]
    exact hbase
  obtain ⟨D,hsub,hD,hd⟩ := mem_nhds_iff.mp (hc (hN.mem_nhds hx))
  let U := D ∩ c.target
  have hOpen : IsOpen U := hD.inter c.openTarget
  have hB : ∀ y ∈ U, spatialB c y = L * L.transpose := by
    intro y h
    unfold spatialB
    rw [hg _ (hsub h.1)]
  have hu : y₀ ∈ U := ⟨hd,hy⟩
  refine ⟨fun _ => 0, U,hOpen,hu,inter_subset_right,?_⟩
  intro y h
  refine ⟨?_, differentiableAt_const _, ?_⟩
  · rwa [hB y h, ← hB _ hu]
  · have ht : elastic c W =ᶠ[𝓝 y] fun _ => elastic c W y :=
      Filter.mem_of_superset (hOpen.mem_nhds h) fun z hz => by change elastic c W z = elastic c W y; unfold elastic; rw [hB z hz,hB y h]
    intro i
    rw [divLocallyConstant _ _ ht, fderiv_const]
    rfl
end
end Ericksen.Local
