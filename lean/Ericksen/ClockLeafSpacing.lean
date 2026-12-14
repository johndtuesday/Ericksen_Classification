import Ericksen.NormalClockCoordinates
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section

/-- A C³ Cartesian immersion of equal dimension is a genuine chart between
open neighborhoods, and the local inverse is C³ at the image of the mark. -/
theorem clock_chart_inverse {X : V→V} {z : V} (s : ContDiffAt ℝ 3 X z)
    (rank : Function.Injective (fderiv ℝ X z)) :
    ∃ e : PartialHomeomorph V V,(e : V→V)=X ∧ z∈e.source ∧ X z∈e.target ∧
      ContDiffAt ℝ 3 e.symm (X z) := by
  obtain ⟨a,ha⟩:=normal_immersion_invertible rank
  have d : HasFDerivAt X (a : V→L[ℝ]V) z := ha ▸ (s.differentiableAt (by decide)).hasFDerivAt
  let e:=s.toPartialHomeomorph X d (by decide)
  have hz : z∈e.source:=s.mem_toPartialHomeomorph_source d (by decide)
  exact ⟨e,rfl,hz,e.map_source hz,s.to_localInverse d (by decide)⟩

/-- The three entries of equation (C.2) at a coordinate point in the
pressure-normalized gauge. W is the Euclidean representative of the leaf gradient. -/
def clockSpacingAt (X N : V→V) (L : V→ℝ) (y : V) : Prop :=
  (∃ W : V,dot W (pd 0 X y)=0 ∧ (∀ i : Fin 3,i≠0 → dot W (pd i X y)=pd i L y) ∧
    ∀ i j : Fin 3,i≠0 → j≠0 → pd i (pd j L) y=dot W (pd i (pd j X) y)) ∧
  (∀ i a : Fin 3,i≠0 → a≠0 → pd 0 (shapeEntry X N i a) y =
    -L y*(shapeEntry X N i 1 y*shapeEntry X N 1 a y+shapeEntry X N i 2 y*shapeEntry X N 2 a y)) ∧
  pd 0 (Real.log ∘ L) y+L y*(shapeColumn X N 1 y 1+shapeColumn X N 2 y 2)=0

/-- Lemma C.2 from the ambient Euclidean uniaxial metric and projector
pressure alone. The chart, clock label, and lapse through the given point
are constructed. The normalized pressure profile vanishes identically. -/
theorem clock_leaf_spacing {n F : V→V} {p : V→ℝ} {x : V} {t : ℝ} (pos : 0<t) (distinct : t≠1)
    (sn : ContDiffAt ℝ 3 n x) (sf : ContDiffAt ℝ 3 F x)
    (g : ∀ᶠ y in 𝓝 x,dot (n y) (n y)=1 ∧ pullMetric F y=1+(t^2-1) • vecMulVec (n y) (n y))
    (bal : pressureBalances (fun y=>vecMulVec (n y) (n y)) p x) :
    ∃ (u : V→ℝ) (X : V→V) (L : V→ℝ),X 0=x ∧ ContDiffAt ℝ 4 u x ∧ ContDiffAt ℝ 3 X 0 ∧
      ContDiffAt ℝ 3 L 0 ∧ normalChart X (n ∘ X) L 0 ∧ ∀ᶠ y in 𝓝 (0:V),
        Function.Injective (fderiv ℝ X y) ∧ u (X y)=u x+y 0 ∧ p (X y)+Real.log (L y)=0 ∧
          clockSpacingAt X (n ∘ X) L y := by
  obtain ⟨u,su,sb,h⟩:=regular_normal_flow_data pos distinct sn sf g bal
  obtain ⟨X,base,sx,coord⟩:=normal_clock_coordinates _ u x sb su (h.mono fun _ a=>a.2)
  let L (y : V):=Real.exp (-p (X y))
  have regP:=normal_pressure_C3 sn bal
  have sl : ContDiffAt ℝ 3 L 0 := ((show ContDiffAt ℝ 3 p (X 0) by rwa [base]).comp 0 sx).neg.exp
  have lim : Tendsto X (𝓝 0) (𝓝 x) := by simpa only [base] using sx.continuousAt.tendsto
  have labels : ∀ᶠ y in 𝓝 x, HasFDerivAt u (Ericksen.OneTwist.pressureLeafForm n p y) y ∧ dot (n y) (n y)=1 := (h.and g).mono fun _ a=>⟨a.1.1,a.2.1⟩
  have chart : normalChart X (n ∘ X) L 0 := normal_chart_from_clock
    ((sx.eventually (by decide)).mono fun _ a=>a.differentiableAt (by decide))
    (lim.eventually labels)
    (coord.mono fun _ a=>a.2.1) (coord.mono fun _ a=>a.2.2)
  have rank:=coord.mono fun _ a=>a.1
  rw [←base] at sf sn g bal
  obtain ⟨_,laws⟩:=normal_leaf_spacing pos distinct sx sf (sn.of_le (by decide)) (sl.of_le (by decide))
    (g.mono fun _ a=>a.2) chart rank bal
  have logeq : Real.log ∘ L=fun y=>-((p ∘ X) y) := funext fun y=>Real.log_exp _
  refine ⟨u,X,L,base,su,sx,sl,chart,?_⟩
  filter_upwards [coord,laws,sx.eventually (by decide),sl.eventually (by decide),
    sx.continuousAt.tendsto.eventually (sn.eventually (by decide)),eventually_eventually_nhds.mpr chart,
    sx.continuousAt.tendsto.eventually (eventually_eventually_nhds.mpr bal)] with y c a rx rl rn ch bp
  have d:=normal_pressure_readings (rx.of_le (by decide)) (rn.differentiableAt (by decide)) (rl.differentiableAt (by decide)) ch c.1 bp
  refine ⟨c.1,c.2.2,by simp [L],a.1,a.2.1,?_⟩
  rw [logeq,←d.2]
  unfold pd
  have dp:=bp.self_of_nhds.1.comp y (rx.differentiableAt (by decide))
  rw [dp.hasFDerivAt.neg.fderiv];simp

end
end Ericksen.Repeated
