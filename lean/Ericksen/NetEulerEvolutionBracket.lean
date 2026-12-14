import Ericksen.SmoothTangentStateLift
namespace Ericksen.OneTwist
open Set Matrix Filter Topology MvPolynomial Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The real ambient evolution vector at a nine-coordinate state. -/
def netEvolutionVector (i : Fin 3) (x : Vec 9) : Vec 9 := fun k=>eval x (netEvolutionFields i k)

/-- Smoothness of the evaluated physical evolution fields. -/
theorem net_evolution_vector_smooth (i : Fin 3) : ContDiff ℝ ∞ (netEvolutionVector i) := by
  have reg (p : Poly 9) : ContDiff ℝ ∞ (fun x : Vec 9=>eval x p) := by
    induction p using MvPolynomial.induction_on with
    | C r => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Vec 9=>r))
    | add p q hp hq => simpa using hp.add hq
    | mul_X p j hp => simpa using hp.mul (ContinuousLinearMap.proj j : Vec 9 →L[ℝ] ℝ).contDiff
  exact contDiff_pi.mpr fun k=>reg (netEvolutionFields i k)

/-- The infinitesimal weighted dilation is linear, with itself as derivative. -/
theorem net_euler_jet (x : Vec 9) :
    let E : Vec 9 →L[ℝ] Vec 9 := ContinuousLinearMap.pi fun k=>(netStateWeight k : ℝ) • ContinuousLinearMap.proj k
    HasFDerivAt netEuler E x ∧ ContDiff ℝ ∞ netEuler := by
  intro E
  exact ⟨E.hasFDerivAt,E.contDiff⟩

/-- Differentiating the weighted scaling identity on the whole state
space gives the bracket of the Euler field with each evolution field. -/
theorem net_euler_evolution_bracket (i : Fin 3) (x : Vec 9) :
    fderiv ℝ (netEvolutionVector i) x (netEuler x)-fderiv ℝ netEuler x (netEvolutionVector i x)=netEvolutionVector i x := by
  let path:=fun (t : ℝ) (k : Fin 9)=>t^(netStateWeight k)*x k
  have origin : path 1=x:=by funext k;simp [path]
  have vel : HasDerivAt path (netEuler x) 1 := by
    apply hasDerivAt_pi.mpr;intro k
    simpa [path,netEuler] using (hasDerivAt_pow (netStateWeight k) (1:ℝ)).mul_const (x k)
  have eq (t : ℝ) (k) : netEvolutionVector i (path t) k=t^(netStateWeight k+1)*netEvolutionVector i x k :=
    net_evolution_scale x t i k
  have d:=(net_evolution_vector_smooth i).differentiable (by decide) (path 1)
  have jet:=d.hasFDerivAt.comp_hasDerivAt 1 vel
  rw [origin] at jet
  funext k
  have hk:=(hasDerivAt_pi.mp jet) k
  change HasDerivAt (fun t=>netEvolutionVector i (path t) k) _ 1 at hk
  simp_rw [eq] at hk
  have h:=hk.unique ((hasDerivAt_pow (netStateWeight k+1) (1:ℝ)).mul_const (netEvolutionVector i x k))
  simp only [one_pow,mul_one,Nat.cast_add,Nat.cast_one] at h
  rw [(net_euler_jet x).1.fderiv]
  change fderiv ℝ (netEvolutionVector i) x (netEuler x) k-(netStateWeight k : ℝ)*netEvolutionVector i x k=_
  linear_combination h

/-- The physical evolution table gives the vector pushforward of each
normalized coordinate direction, with the nine entries assembled together. -/
theorem physical_net_evolution_related {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let e:=normalizedNetField L (Real.sqrt ρ) (Real.sqrt (ρ+1))
    let S:=netNineState e (normalizedNetBends L (Real.sqrt ρ) (Real.sqrt (ρ+1)))
    ∀ᶠ y in 𝓝 F.base.coords,∀ i,fderiv ℝ S y (e i y)=netEvolutionVector i (S y) := by
  intro ρ e S
  filter_upwards [physical_net_transport pos inj net ord,net.2.2.2] with y transport reg
  have sm : ContDiffAt ℝ ∞ S y:=contDiffAt_pi.mpr (net_nine_smooth reg.1 _ _)
  intro i;funext k
  have col:=DFunLike.congr_fun ((hasFDerivAt_pi'.mp (sm.differentiableAt (by decide)).hasFDerivAt k).fderiv) (e i y)
  exact col.symm.trans (transport i k)
end
end Ericksen.OneTwist
