import Ericksen.PolarShellPhaseBound
import Ericksen.PolarAnnularDerivatives

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Values measured on a finite section: squared orbit speed, signed volume
density and the three transverse metric entries. The latter two limits carry
the same log-radius factor. -/
structure PoleMetricReadings (U : Set P) (s : ℕ→OrbitSection) (Y : Generator 1)
    (G : Sym) (μ v : ℝ) : Prop where
  speed : ∀ x∈U,Tendsto (fun n=>(properOrbitReading Y (s n) x).speed x) atTop (𝓝 v)
  density : ∀ x∈U,Tendsto (fun n=>(properOrbitReading Y (s n) x).density x) atTop (𝓝 (Real.exp (2*x 0)*μ))
  metric : ∀ x∈U,Tendsto (fun n=>(properOrbitReading Y (s n) x).metric x) atTop (𝓝 (Real.exp (2*x 0) • G))

/-- The actual longitudinal symbol has a constant limit even in log
coordinates. The signed density and inverse metric cancel their conformal
factors and the opposite section supplies its limiting squared speed. -/
theorem pole_row_symbol_from_metrics {U s t Y D G H μ ν v w}
    (first : PoleMetricReadings U s Y G μ v) (second : PoleMetricReadings U t D H ν w)
    (det : discr G≠0) {x : P} (hx : x∈U) :
    Tendsto (fun n=>properRowSymbol (s n) (t n) Y D x) atTop (𝓝 (fluxSymbol μ w G)) :=
  flux_limit (Real.exp_pos _).ne' det (first.density x hx) (second.speed x hx) (first.metric x hx)

/-- Agreement of two phase fields on an open patch preserves both
variable-coefficient flux divergences and curl, as well as all raw jets. -/
theorem pole_raw_rows_congr {U b a c F ε a₀ c₀} (op : IsOpen U) (r : PolarRawRows U b a c F ε a₀ c₀)
    {v : ℕ→P→P} (eq : ∀ n x,x∈U → b n x=v n x) : PolarRawRows U v a c F ε a₀ c₀ := by
  refine ⟨fun k=>⟨(r.jets k).1,(r.jets k).2.1,(r.jets k).2.2.1.congrOn op eq,(r.jets k).2.2.2⟩,
    r.firstLimit,r.secondLimit,?_⟩
  intro n x hx
  have near : b n =ᶠ[𝓝 x] v n:=Filter.mem_of_superset (op.mem_nhds hx) (eq n ·)
  have jac : phaseJac (b n) x=phaseJac (v n) x:=by
    funext i j
    have component : (fun y=>b n y j) =ᶠ[𝓝 x] fun y=>v n y j:=near.mono (fun y hy=>congrFun hy j)
    exact DFunLike.congr_fun (component.fderiv_eq (𝕜:=ℝ)) _
  have div (s : P→Sym) : fluxDiv s (b n) x=fluxDiv s (v n) x:=by
    have e (i) : fluxComponent s (b n) i =ᶠ[𝓝 x] fluxComponent s (v n) i:=near.mono (fun y hy=>by dsimp [fluxComponent];rw [hy])
    exact congrArg₂ (·+·) (DFunLike.congr_fun (e 0).fderiv_eq _) (DFunLike.congr_fun (e 1).fderiv_eq _)
  rw [←jac,←div,←div];exact r.equations n x hx

/-- Local section realizations on their own tails imply the raw balance cover
for the same developed field. Geometric bounds, limits of speeds, densities
and metric entries, chart agreement and physical pressure laws are the inputs. -/
theorem pole_raw_cover_of_realized_sections (U : Set P) (raw : ℕ→P→P) (ε : ℕ→ℝ) (Y D : Generator 1)
    (G H : Sym) (μ ν v w : ℝ) (dg : discr G≠0) (dh : discr H≠0)
    (pieces : ∀ x∈U,∃ R>0,closedBall x R⊆U ∧ ∃ (N : ℕ) (s t : ℕ→OrbitSection) (kp km L M : ℝ),
      let B:=ball x R
      PoleSectionBounds B s Y ∧ PoleSectionBounds B t D ∧
      PoleMetricReadings B s Y G μ v ∧ PoleMetricReadings B t D H ν w ∧
      (∀ n,(t n).scale=(s n).scale ∧ (s n).scale=ε (n+N) ∧ (s n).scale≠0) ∧
      (∀ n,∃ ch : Chart,properSectionRealization B (s n) (t n) Y D kp km L M ch) ∧
      ∀ n y,y∈B → poleSectionPhase (s n) (t n) Y D y=raw (n+N) y) :
    PoleRawCover U raw ε (fluxSymbol μ w G) (fluxSymbol ν v H) := by
  intro x hx
  obtain ⟨R,pr,sub,N,s,t,kp,km,L,M,bs,bt,ms,mt,sc,phys,read⟩:=pieces x hx
  have rows:=polar_realized_section_rows isOpen_ball s t Y D kp km L M _ _ bs bt (fun n=>(sc n).1)
    (fun n=>(sc n).2.2) phys (fun _ hy=>pole_row_symbol_from_metrics ms mt dg hy)
    (fun _ hy=>pole_row_symbol_from_metrics mt ms dh hy)
  have data:=pole_raw_rows_congr isOpen_ball rows read
  rw [show (fun n=>(s n).scale)=(fun n=>ε (n+N)) from funext (fun n=>(sc n).2.1)] at data
  exact ⟨R,pr,sub,N,_,_,_,data⟩

end
end Ericksen.Plane.Dilation
