import Ericksen.RegularNetSectionReturn
import Ericksen.NetCoordinatePolynomials
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Compatibility
open scoped ContDiff
open Ericksen.Frame Ericksen.Plane
noncomputable section

/-- Joint state used to propagate a prescribed kernel velocity, ordered as
the nine determined measurements followed by the three logarithmic lengths. -/
def netLogState (d : V) (L : Fin 3 → V → ℝ) (x : V) : Vec 9 × V :=
  (physicalNetState d L x, fun i=>L i x)

/-- The coordinate right-hand side after the single factor exp(Lᵢ) is
removed. Both parts depend only on the nine measured state variables. -/
def netLogColumn (A C : ℝ) (i : Fin 3) (s : Vec 9) : Vec 9 × V :=
  (netDirectionScales A C i • netEvolutionVector i s,
   netLogRows (fun k=>netBendScales A C k * s (Fin.castAdd 3 k)) i)

/-- The state-dependent part of each coordinate column is globally smooth. -/
theorem net_log_column_smooth (A C : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (netLogColumn A C i) := by
  apply ContDiff.prodMk (contDiff_const.smul (net_evolution_vector_smooth i))
  have b (k : Fin 6) : ContDiff ℝ ∞ (fun s : Vec 9=>netBendScales A C k * s (Fin.castAdd 3 k)) :=
    contDiff_const.mul (ContinuousLinearMap.proj _ : Vec 9 →L[ℝ] ℝ).contDiff
  apply contDiff_pi.mpr;intro j
  fin_cases i <;> fin_cases j
  exact (b 5).sub (b 3)
  exact (b 5).neg
  exact b 3
  exact b 4
  exact (b 1).sub (b 4)
  exact (b 1).neg
  exact (b 2).neg
  exact b 0
  exact (b 2).sub (b 0)

/-- All twelve Cartesian rates at every nearby physical point with ordered
positive gap ratio. The lengths enter each column through just exp(Lᵢ). -/
theorem physical_net_log_columns {d : V} {f : BasedFrame d} {F J : Chart} {L : Fin 3 → V → ℝ}
    (pos : ∀ i,0<d i) (inj : Function.Injective d) (net : physicalPrincipalNet f F J L)
    (ord : 0<netRatio (fun i=>(d i)⁻¹)) :
    let ρ:=netRatio (fun i=>(d i)⁻¹)
    let T:=netLogState d L
    ∀ᶠ x in 𝓝 F.base.coords, ContDiffAt ℝ ∞ T x ∧ ∀ i,
      fderiv ℝ T x (basisVector i)=Real.exp ((T x).2 i) • netLogColumn (Real.sqrt ρ) (Real.sqrt (ρ+1)) i (T x).1 := by
  intro ρ T
  let S:=physicalNetState d L
  let A:=Real.sqrt ρ
  let C:=Real.sqrt (ρ+1)
  have ha : A≠0 := (Real.sqrt_pos.mpr ord).ne'
  have hc : C≠0 := (Real.sqrt_pos.mpr (by linarith : 0<ρ+1)).ne'
  filter_upwards [physical_net_evolution_related pos inj net ord,net.2.2.2.eventually_nhds] with x state loc
  have reg:=loc.self_of_nhds.1
  have ss : ContDiffAt ℝ ∞ S x := contDiffAt_pi.mpr (net_nine_smooth reg A C)
  have sl : ContDiffAt ℝ ∞ (fun z i=>L i z) x := contDiffAt_pi.mpr reg
  refine ⟨ss.prodMk sl,?_⟩
  have restore (k : Fin 6) : netBendScales A C k * S x (Fin.castAdd 3 k)=netBends L x k := by
    have nz : netBendScales A C k≠0 := by
      fin_cases k;exact one_ne_zero;exact hc;exact one_ne_zero;exact ha;exact hc;exact ha
    simp only [S,physicalNetState,netNineState,Fin.append_left,normalizedNetBends]
    change netBendScales A C k * (netBends L x k / netBendScales A C k) = _
    field_simp
  intro i
  have nz : netDirectionScales A C i≠0 := by fin_cases i;exact ha;exact hc;exact one_ne_zero
  have basis : basisVector i = Real.exp (L i x) • netDirectionScales A C i • normalizedNetField L A C i x := by
    simp [normalizedNetField,netFrameField,smul_smul,nz,←Real.exp_add]
  have dt:=(ss.differentiableAt (by decide)).hasFDerivAt.prodMk (sl.differentiableAt (by decide)).hasFDerivAt
  change fderiv ℝ (fun z=>(S z,fun k=>L k z)) x _ = _
  rw [dt.fderiv]
  apply Prod.ext
  · change fderiv ℝ S x (basisVector i)=Real.exp (L i x) • netDirectionScales A C i • netEvolutionVector i (S x)
    rw [basis,map_smul,map_smul]
    exact congrArg (fun t : Vec 9 => Real.exp (L i x) • netDirectionScales A C i • t) (state i)
  · funext j
    change fderiv ℝ (fun z k=>L k z) x (basisVector i) j=Real.exp (L i x)*netLogRows (fun k=>netBendScales A C k * S x (Fin.castAdd 3 k)) i j
    have comp : pd i (L j) x = fderiv ℝ (fun z k=>L k z) x (basisVector i) j :=
      DFunLike.congr_fun ((hasFDerivAt_pi'.mp (sl.differentiableAt (by decide)).hasFDerivAt j).fderiv) _
    rw [←comp]
    change pd i (L j) x=_
    rw [net_pd_from_frame,net_log_gradient reg (loc.mono fun _ h=>h.2.1),funext restore]
    rfl
end
end Ericksen.OneTwist
