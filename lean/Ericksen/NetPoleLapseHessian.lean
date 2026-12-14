import Ericksen.NetPoleLeafMetric
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The diagonal entry of the covariant lapse Hessian after raising the output
index. The two terms involve the selected direction and its horizontal complement. -/
theorem net_leaf_hessian_diag {L : Fin 3 → V → ℝ} {y : V}
    (near : ∀ᶠ z in 𝓝 y,∀ m,ContDiffAt ℝ ∞ (L m) z) {t : V} {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0) :
    t i*netLeafHessian L t n i i y = netLapse L n y*
      (t i*(netD L i (netD L i (L n)) y+(netD L i (L n) y)^2)+
        t j*netD L j (L i) y*netD L j (L n) y) := by
  rw [netLeafHessian,net_sum_three_labels ij ni nj,net_lapse_second near]
  simp [net_leaf_gamma_eq nz,netLeg,netSlope,net_log_offdiag,ni,ni.symm,nj,nj.symm,ij,ij.symm,
    net_lapse_first _ _ ((near.self_of_nhds n).differentiableAt (by decide))]
  field_simp [nz i ni.symm,nz j nj.symm]; ring

/-- The mixed covariant lapse Hessian is independent of both horizontal weights.
The differentiated lapse is the original coordinate length. -/
theorem net_leaf_hessian_cross {L : Fin 3 → V → ℝ} {y : V}
    (near : ∀ᶠ z in 𝓝 y,∀ m,ContDiffAt ℝ ∞ (L m) z) {t : V} {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0) :
    netLeafHessian L t n i j y = netLapse L n y*
      (netD L i (netD L j (L n)) y+netD L i (L n) y*(netD L j (L n) y-netD L j (L i) y)) := by
  rw [netLeafHessian,net_sum_three_labels ij ni nj,net_lapse_second near]
  simp [net_leaf_gamma_eq nz,netLeg,netSlope,net_log_offdiag,ni,ni.symm,nj,nj.symm,ij,ij.symm,
    net_lapse_first _ _ ((near.self_of_nhds n).differentiableAt (by decide))]
  ring

/-- The physical Darboux equations in actual derivatives of the original
Lamé lengths, on one neighborhood and for every ordering of the three indices. -/
theorem physical_log_darboux {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i j k : Fin 3,i≠j → k≠i → k≠j →
      netD L i (netD L k (L j)) y=netD L i (L j) y*(netD L k (L i) y-netD L k (L j) y) ∧
      ∀ a b : ℝ,let t:=fun n=>a+b*d n
        t i*(netD L i (netD L i (L j)) y+(netD L i (L j) y)^2)+
        t j*(netD L j (netD L j (L i)) y+(netD L j (L i) y)^2)+
        t k*netD L k (L i) y*netD L k (L j) y=0 := by
  filter_upwards [physical_net_darboux pos net,net.2.2.2] with y rows reg
  intro i j k ij ki kj
  simpa [netSlope,net_log_offdiag,net_log_offdiag_jet reg.1,ij,ij.symm,ki,kj] using rows i j k ij ki kj
end
end Ericksen.OneTwist
