import Ericksen.OrthogonalNetFlatness
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
  Ericksen.Plane.Dilation Ericksen.Plane.CylinderModes Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The zero-diagonal angular matrix G of §F.1.1 in the indicated
principal frame, with the six entries ordered p,r,q,u,s,v. -/
def netAngularMatrix (B : Vec 6) : Mat := ![![0,B 0,B 1],![B 2,0,B 3],![B 4,B 5,0]]

/-- In the first unit frame every Koszul coefficient is the appropriate
component of eⱼ × G eᵢ. This identifies the log-length readings with the
six geometric entries of the angular matrix and fixes the sign. -/
theorem net_angular_koszul (B : Vec 6) (i j k : Fin 3) :
    gamma (fun _=>1) (netBracketSlots B) i j k=
      crossProduct (basisVector j) (fun a=>netAngularMatrix B a i) k := by
  have last (a b c : ℝ) : (![a,b,c] : V) 2=c:=rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp +decide [gamma,coeff,netBracketSlots,netAngularMatrix,basisVector,cross_apply,idx,finProdFinEquiv,smul_eq_mul,last] <;> ring

/-- Differentiate the actual developed frame components of any smooth
Euclidean net. The resulting covariant derivative has the Koszul
coefficients of its constant weighted Gram matrix. -/
theorem net_developed_connection {F : V → V} {L : Fin 3 → V → ℝ} {w z : V} (nz : ∀ i,w i≠0)
    (data : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ ∞ F y ∧ (∀ i,ContDiffAt ℝ ∞ (L i) y) ∧
      ∀ S T,Tilt.derivativeMetric F y S T=netMetric L w y S T) :
    ∀ᶠ y in 𝓝 z,∀ i j a,
    let Vj:=fun k t=>velocity (netFrameField L) (fun b u=>F u b) k a t
    netD L i (Vj j) y=∑ k,gamma w (netBracketSlots (netBends L y)) i j k*Vj k y := by
  obtain ⟨U,sub,op,mem⟩:=mem_nhds_iff.mp data
  let E:=netFrameField L
  let x:=fun t=>netBracketSlots (netBends L t)
  let real:=of_development op E x (fun b t=>F t b) w nz
    (fun y hy i=>((sub hy).2.1 i).neg.exp.smul contDiffAt_const)
    (fun y hy b=>contDiffAt_pi.mp (sub hy).1 b)
    (fun y hy=>net_bracket_expansion (sub hy).2.1)
    (fun y hy=>net_developed_gram ((sub hy).1.differentiableAt (by decide)) (sub hy).2.2)
  filter_upwards [op.mem_nhds mem] with y hy
  exact real.connection y hy

/-- G acts on the actual developed spatial unit frame, component by
component, throughout the normalized chart. -/
theorem physical_net_angular_action {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (net : physicalPrincipalNet f F J L) :
    ∀ᶠ y in 𝓝 F.base.coords,∀ i j a,
    let e:=fun k t=>principalColumn f.axes k (placed F t) a
    netD L i (e j) y=∑ k,crossProduct (basisVector j) (fun b=>netAngularMatrix (netBends L y) b i) k*e k y := by
  have sf : ∀ᶠ y in 𝓝 F.base.coords,ContDiffAt ℝ ∞ (placed F) y := by
    filter_upwards [F.openSource.mem_nhds F.hasBase] with y hy;exact F.smooth.contDiffAt (F.openSource.mem_nhds hy)
  have cn:=net_developed_connection (fun _=>one_ne_zero) ((sf.and net.2.2.2).mono
    fun y ⟨sm,h⟩=>⟨sm,h.1,fun S T=>(h.2.2.2 S T).1⟩)
  have dirs : ∀ᶠ y in 𝓝 F.base.coords,∀ i a,
      velocity (netFrameField L) (fun b t=>placed F t b) i a y=principalColumn f.axes i (placed F y) a := by
    filter_upwards [sf,net_frame_push net] with y sm h
    intro i a
    exact (DFunLike.congr_fun (hasFDerivAt_pi'.mp (sm.differentiableAt (by decide)).hasFDerivAt a).fderiv _).trans
      (congrFun (h i) a)
  filter_upwards [cn,dirs,eventually_eventually_nhds.mpr dirs] with y law cols loc
  intro i j a
  have cg : velocity (netFrameField L) (fun b t=>placed F t b) j a =ᶠ[𝓝 y] fun t=>principalColumn f.axes j (placed F t) a :=loc.mono fun _ h=>h j a
  have eq:=cg.fderiv_eq (𝕜:=ℝ)
  change (fderiv ℝ _ y) _=_
  rw [←eq]
  exact (law i j a).trans (Finset.sum_congr rfl fun k _=>by rw [net_angular_koszul];exact congrArg (_*·) (cols k a))
end
end Ericksen.OneTwist
