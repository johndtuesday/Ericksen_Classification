import Ericksen.NetNullPoleCovector
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The constant metric coefficients recovered from a lapse covector and a
normalized null companion. This identity applies to both null and nonnull
values of the lapse wherever the companion denominator is nonzero. -/
theorem net_null_pair_metric {p q s A B : ℝ} (hp : p≠0) (hq : q≠0) (hs : s≠0)
    (null : p= -q*s^2) (hn : p*A+q*s*B≠0) (u v : ℝ) :
    let k:=((-q*s)*u+p*v)/(p*A+q*s*B)
    u^2/p+v^2/q=2*(-q*s)⁻¹*(A*u+B*v)*k-(p*A^2+q*B^2)/(-q*s)^2*k^2 := by
  dsimp only
  have hc : -q*s ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq) hs
  field_simp [hp,hq,hs,hn,hc]; rw [null]; ring

/-- Develop a pole leaf even at a nonzero null lapse covector. Pairing with a
chosen complementary null direction keeps the integrated coframe independent.
The lapse is the first flat coordinate throughout the resulting chart. -/
theorem net_null_pole_development {L : Fin 3 → V → ℝ} {t : V} {n i j : Fin 3} {z : V}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0)
    (reg : ∀ᶠ y in 𝓝 z,∀ k,ContDiffAt ℝ ∞ (L k) y)
    (h : ∀ᶠ y in 𝓝 z,netPoleHessianZero L t n i j y)
    (null : netLapseNorm L t n i j z=0) (live : netLapseForm L n i z≠0) :
    netAffineLeafDevelopment L t n i j z := by
  obtain ⟨s,hs,weight,pair⟩ := net_null_direction (nz i ni.symm) live null
  let N:=netNullPairing L t n i j s
  have smooth (y) (sm : ∀ m,ContDiffAt ℝ ∞ (L m) y) : ContDiffAt ℝ ∞ N y :=
    (contDiffAt_const.mul (net_lapse_form_smooth sm n i)).add (contDiffAt_const.mul (net_lapse_form_smooth sm n j))
  have nonzero : ∀ᶠ y in 𝓝 z,N y≠0 := (smooth z reg.self_of_nhds).continuousAt.eventually_ne (show N z≠0 from pair)
  let A := fun y=>(-t j*s)*(netLapse L i y*(N y)⁻¹)
  let B := fun y=>t i*(netLapse L j y*(N y)⁻¹)
  let c := -t j*s
  have hc : c≠0 := mul_ne_zero (neg_ne_zero.mpr (nz j nj.symm)) hs
  apply net_leaf_develop_of_companion A B 0 c⁻¹ 0 (by simp [hc]) reg
  · filter_upwards [reg,h,nonzero] with y sm hy hn
    have invN := (smooth y sm).inv hn
    exact ⟨contDiffAt_const.mul ((sm i).exp.mul invN),contDiffAt_const.mul ((sm j).exp.mul invN),
      net_null_companion_closed ij ni nj nz hs weight sm hy hn⟩
  · have eq : netLapse L i z*netLapseForm L n i z*B z-netLapse L j z*netLapseForm L n j z*A z=
        netLapse L i z*netLapse L j z := by
      dsimp only [A,B]; field_simp [show N z≠0 from pair]; dsimp only [N,netNullPairing]; ring
    rw [eq]; exact mul_pos (Real.exp_pos _) (Real.exp_pos _)
  · have lim : Tendsto (netSliceMap z i j) (𝓝 0) (𝓝 z) := by
      simpa [netSliceMap] using (net_slice_deriv z i j 0).continuousAt.tendsto
    filter_upwards [net_pole_norm_on_leaf ij ni nj nz reg h,lim.eventually nonzero] with x hz hn
    intro y u v h₁ k
    have nullAt : t i*(netLapseForm L n i y)^2+t j*(netLapseForm L n j y)^2=0 := hz.trans null
    have eq := net_null_pair_metric (nz i ni.symm) (nz j nj.symm) hs weight hn
      (netLapse L i y*u) (netLapse L j y*v)
    dsimp only at eq
    rw [nullAt,zero_div,zero_mul,sub_zero] at eq
    dsimp only [h₁,k,A,B,c,N,netNullPairing]
    calc
      _ = _ := eq
      _ = _ := by ring

/-- For the actual physical net all nearby marks and all simple poles have
flat lapse coordinates wherever the indicated horizontal lapse derivative is
nonzero. In particular this covers every fully coupled pole of either signature,
including a nonzero null gradient at the middle pole. -/
theorem physical_affine_pole_leaf {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ k,0<d k) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L) :
    ∀ᶠ z in 𝓝 F.base.coords,∀ n i j : Fin 3,i≠j → n≠i → n≠j → ∀ b : ℝ,b≠0 →
      netD L i (L n) z≠0 → netAffineLeafDevelopment L (fun m=> -b*d n+b*d m) n i j z := by
  have smooth := net.2.2.2.mono fun _ h=>h.1
  filter_upwards [eventually_eventually_nhds.mpr smooth,
    eventually_eventually_nhds.mpr (physical_net_pole_zero pos inj net)] with z reg near
  intro n i j ij ni nj b hb live
  let t := fun m=> -b*d n+b*d m
  have nz (m) (mn : m≠n) : t m≠0 := by
    change -b*d n+b*d m≠0; rw [show -b*d n+b*d m=b*(d m-d n) by ring]
    exact mul_ne_zero hb (sub_ne_zero.mpr (inj.ne mn))
  have hess : ∀ᶠ y in 𝓝 z,netPoleHessianZero L t n i j y := by
    filter_upwards [near] with y h
    obtain ⟨_,_,ii,ij'⟩ := h n i j ij ni nj b hb
    obtain ⟨_,_,jj,ji⟩ := h n j i ij.symm nj ni b hb
    intro r s
    fin_cases r <;> fin_cases s
    exact ii
    exact ij'
    exact ji
    exact jj
  by_cases null : netLapseNorm L t n i j z=0
  · apply net_null_pole_development ij ni nj nz reg hess null
    rw [netLapseForm,net_lapse_first _ _ ((reg.self_of_nhds n).differentiableAt (by decide))]
    exact mul_ne_zero (Real.exp_ne_zero _) live
  · exact net_nonnull_pole_development ij ni nj nz reg hess null
end
end Ericksen.OneTwist
