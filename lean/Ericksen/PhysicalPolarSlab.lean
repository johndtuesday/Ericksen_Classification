import Ericksen.PolarSlabCoordinates
import Ericksen.DescendedPolarPeriod

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Every positive-radius point on a sufficiently thin compact axial slab, at every real
lifted longitude and either pole, is represented by a transported physical chart with the
two uniform stress powers. Its full ambient placement germ traces back to the shell lift. -/
theorem physical_polar_slab_projector {d : V} (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (c : MaterialCircleBand) (q : V) (src : c.sourceCenter=0) (center : c.spatial.field q=0)
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1) (ω e : ℝ) (pw : 0<ω)
    (spin : c.material.spin=ω • U.mulVec (basisVector 2)) (pole : e=0 ∨ e=Real.pi)
    (S : C(shellStrip,AmbientGerm (id : V→V))) (G : shellStrip→V) {N : ℕ} {i : Fin 3} {K η : ℝ}
    (pN : 1≤N) (pη : 0<η)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (rate : polarSpectralRates d c U 1 e S G N i K η) (l h : ℝ) (pl : 0<l) :
    ∃ L>0,∃ ε>0,∀ (u z φ : ℝ), u∈Ioo 0 ε → z∈Icc l h →
      let x:=U.mulVec (cyl u φ (Real.cos e*z))
      let n:=(angularSphereMap U ort (e,0)).val
      ∃ (s : shellStrip) (t : ℝ) (f g : BasedFrame d),s.val.2+ω*t=φ ∧
        f.chart.base.coords=materialShellMark c.sourceCenter U 1 s ∧ S s∈graph (placed f.chart) univ ∧
        g.chart.base.coords=x ∧ placed g.chart =ᶠ[𝓝 x] (fun y=>properRay c.spatial q (placed f.chart (properRay c.material 0 y (-t))) t) ∧
        let a:=materialColumns g g.point i
        let P:=vecMulVec a a
        ∀ v w : V,dot n v=0 → dot n w=0 → ‖v‖≤1 → ‖w‖≤1 →
          |dot v (P.mulVec w)|≤L*u^(2*(N:ℝ)⁻¹) ∧ |dot n (P.mulVec w)|≤L*u^((N:ℝ)⁻¹) := by
  let T:=max |Real.log l| |Real.log (h+1)|
  obtain ⟨L,pL,δ,pδ,est⟩:=transported_polar_tube_projector d pos inj c q src center U ort det ω e pw spin pole S G N i K η T pN pη
    ((abs_nonneg _).trans (le_max_left ..)) phys rate
  let k:=Real.pi/(2*l)
  have pk : 0<k:=by dsimp [k];positivity
  refine ⟨L,pL,min 1 (δ/k),lt_min zero_lt_one (div_pos pδ pk),?_⟩
  intro u z φ hu hz x n
  obtain ⟨s,t,time,angle,ang,rad,height⟩:=polar_slab_coordinates pl pole u z φ ω hu.1 (hu.2.le.trans (min_le_left ..)) hz
  obtain ⟨f,mark,_,_,gr⟩:=section_marked_rep c (S s) (phys s).1 (phys s).2
  have small : |s.val.1-e|<δ:=angle.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ pk).mp (hu.2.trans_le (min_le_right ..)))
  obtain ⟨g,base,eq,bnd⟩:=est s f t time mark gr small
  have physical : properRay c.material 0 f.chart.base.coords t=x:=by
    rw [mark];exact polar_slab_cartesian_mark c src U ort det ω spin s t u (Real.cos e*z) φ rad height ang
  rw [physical] at base eq
  exact ⟨s,t,f,g,ang,mark,gr,base,eq,by simpa only [rad] using bnd⟩

/-- On a connected lifted tube with a descending pressure differential, the one-turn
pressure change vanishes throughout if shrinking test prisms sample that same pressure
with uniform projector rates. Only one starting angle is required for the tests. -/
theorem descended_polar_pressure_returns {l h a T α M : ℝ} (ord : l≤h) (time : 0<T)
    (pa : 0<α) (pM : 0<M) (k : PolarTubeTest l h) (P : ℝ×(ℝ×ℝ)→ℝ)
    (U : Set (ℝ×(ℝ×ℝ))) (op : IsOpen U) (conn : IsPreconnected U)
    (shift : ∀ x∈U,x+(T,0,0)∈U) (dp : DifferentiableOn ℝ P U)
    (desc : ∀ x∈U,fderiv ℝ P (x+(T,0,0))=fderiv ℝ P x)
    (data : ∀ᶠ b : ℝ in 𝓝[>] 0,∃ p : PolarPressurePrism l h a T b,
      (∀ t∈Icc a (a+T),∀ x∈Icc 1 2 ×ˢ Icc l h,
        |p.angular (t,x)|≤M*(b*x.1)^(2*α) ∧ |p.radial (t,x)|≤M*(b*x.1)^(2*α) ∧ |p.axial (t,x)|≤M*(b*x.1)^α) ∧
      ∀ x∈Icc 1 2 ×ˢ Icc l h,(a,b*x.1,x.2)∈U ∧
        p.pressure (a,x)=P (a,b*x.1,x.2) ∧ p.pressure (a+T,x)=P (a+T,b*x.1,x.2)) :
    ∀ x∈U,P (x+(T,0,0))=P x := by
  obtain ⟨c,fixed⟩:=polar_increment_of_descended_differential P T U op conn shift dp desc
  have small : c=0:=by
    apply shrinking_polar_pressure_period (a:=a) ord time pa pM k
    filter_upwards [data] with b hb
    obtain ⟨p,bnd,ag⟩:=hb
    refine ⟨p,bnd,?_⟩
    intro x hx
    obtain ⟨mem,lo,hi⟩:=ag x hx
    rw [lo,hi]
    simpa using fixed (a,b*x.1,x.2) mem
  exact fun x hx=>sub_eq_zero.mp ((fixed x hx).trans small)

/-- For three projector pressures with zero total differential on a connected open domain,
if the first returns then the increment vector at every admissible translated pair has
the form (0,c,-c). This is the period-vector conclusion after relabeling the selected line. -/
theorem polar_three_increment_shape (P : Fin 3→V→ℝ) (U : Set V) (op : IsOpen U) (conn : IsPreconnected U)
    (dp : ∀ i,DifferentiableOn ℝ (P i) U)
    (bal : ∀ x∈U,fderiv ℝ (P 0) x+fderiv ℝ (P 1) x+fderiv ℝ (P 2) x=0)
    {x y : V} (hx : x∈U) (hy : y∈U) (first : P 0 y=P 0 x) :
    ∃ c : ℝ,(fun i=>P i y-P i x)=![0,c,-c] := by
  let F:=fun z=>P 0 z+P 1 z+P 2 z
  have dF (z : V) (hz : z∈U) : HasFDerivAt F (0 : V →L[ℝ] ℝ) z:=by
    have der (i) := ((dp i).differentiableAt (op.mem_nhds hz)).hasFDerivAt
    simpa only [F,bal z hz] using ((der 0).add (der 1)).add (der 2)
  have same:=op.is_const_of_fderiv_eq_zero conn (fun z hz=>(dF z hz).differentiableAt.differentiableWithinAt)
    (fun z hz=>(dF z hz).fderiv) hx hy
  change P 0 x+P 1 x+P 2 x=P 0 y+P 1 y+P 2 y at same
  refine ⟨P 1 y-P 1 x,?_⟩
  funext i;fin_cases i
  · simp [first]
  · rfl
  · change P 2 y-P 2 x= -(P 1 y-P 1 x);linarith

end
end Ericksen.Plane.Dilation
