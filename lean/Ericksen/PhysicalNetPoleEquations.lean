import Ericksen.NetPoleLapseHessian
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- All three pole equations (P) hold on the actual physical net. The normal
inverse weight may be zero. Gauss uses the intrinsic leaf curvature, Codazzi
uses the covariant derivative of the measured diagonal shape, and the normal
equation uses the intrinsic Hessian of the actual lapse and a coordinate derivative. -/
theorem physical_net_pole_equations {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ n i j : Fin 3,i≠j → n≠i → n≠j → ∀ a b : ℝ,
      let t:=fun m=>a+b*d m
      (∀ m,m≠n → t m≠0) →
      netLeafGauss t (netBends L y) (fun u m=>netD L u (fun z=>netBends L z m) y) n i j =
        t n*netShapeRate L n i y*netShapeRate L n j y ∧
      (∀ k,k≠n → netLeafCodazziRate L t n i j k y=netLeafCodazziRate L t n j i k y) ∧
      t i*netLeafHessian L t n i i y =
        -t n*(pd n (netShapeRate L n i) y+netLapse L n y*(netShapeRate L n i y)^2) ∧
      netLeafHessian L t n i j y=0 := by
  have reg := net.2.2.2.mono fun _ h => h.1
  filter_upwards [physical_log_darboux pos net, eventually_eventually_nhds.mpr reg] with y rows near
  intro n i j ij ni nj a b t nz
  have section₁ := (rows i j n ij ni nj).2 a b
  have section₂ := (rows i n j ni.symm ij.symm nj.symm).2 a b
  have hij := (rows i j n ij ni nj).1
  have hji := (rows j i n ij.symm nj ni).1
  have cross := (rows i n j ni.symm ij.symm nj.symm).1
  refine ⟨?_,net_leaf_codazzi_eq ij ni nj nz hij hji,?_,?_⟩
  · rw [net_leaf_gauss_eq _ _ ij ni nj nz]
    simp [netSlope,net_log_offdiag_jet near.self_of_nhds,net_log_offdiag,ij,ij.symm,netShapeRate]
    dsimp only at section₁
    dsimp only [t]
    linear_combination -section₁
  · rw [net_leaf_hessian_diag near ij ni nj nz,net_pd_from_frame L n,show netShapeRate L n i=netD L n (L i) from rfl]
    dsimp only [netShapeRate,t]
    dsimp only at section₂
    linear_combination netLapse L n y*section₂
  · rw [net_leaf_hessian_cross near ij ni nj nz,cross]
    ring

/-- At a simple pole with any nonzero pencil orientation the leaf is intrinsically
flat and every component of the actual lapse Hessian vanishes. Codazzi survives
at the same parameter. These statements hold near the original chart mark. -/
theorem physical_net_pole_zero {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ n i j : Fin 3,i≠j → n≠i → n≠j → ∀ b : ℝ,b≠0 →
      let t:=fun m=> -b*d n+b*d m
      netLeafGauss t (netBends L y) (fun u m=>netD L u (fun z=>netBends L z m) y) n i j=0 ∧
        (∀ k,k≠n → netLeafCodazziRate L t n i j k y=netLeafCodazziRate L t n j i k y) ∧
        netLeafHessian L t n i i y=0 ∧ netLeafHessian L t n i j y=0 := by
  filter_upwards [physical_net_pole_equations pos net] with y rows
  intro n i j ij ni nj b hb t
  have nz (m) (mn : m≠n) : t m≠0 := by
    change -b*d n+b*d m≠0
    rw [show -b*d n+b*d m=b*(d m-d n) by ring]
    exact mul_ne_zero hb (sub_ne_zero.mpr (inj.ne mn))
  have tn : t n=0 := by dsimp [t]; ring
  obtain ⟨ga,co,normal,cross⟩ := rows n i j ij ni nj (-b*d n) b nz
  change t i*_= -t n*_ at normal
  rw [tn,neg_zero,zero_mul] at normal
  change _ = t n*_*_ at ga
  exact ⟨by simpa only [tn,zero_mul] using ga,co,(mul_eq_zero.mp normal).resolve_left (nz i ni.symm),cross⟩
end
end Ericksen.OneTwist
