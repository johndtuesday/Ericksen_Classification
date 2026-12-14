import Ericksen.GlobalCoverSimilarities
import Ericksen.PhysicalOrbitSection
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation
open scoped ContDiff
noncomputable section

/-- Reverse the minus-one physical clock to the plus-one convention used by
the centered proper-similarity flow. -/
def outwardGenerator (g : Generator (-1)) : Generator 1 where
  translation := -g.translation
  rotation := -g.rotation
  skew u v := by
    change dotProduct (-(g.rotation u)) v+dotProduct u (-(g.rotation v))=0
    rw [neg_dotProduct,dotProduct_neg,← neg_add,show dotProduct (g.rotation u) v+dotProduct u (g.rotation v)=0 from g.skew u v,neg_zero]

/-- Reversal negates the actual affine field, including its translation. -/
theorem outward_generator_field (g : Generator (-1)) (x : V) : (outwardGenerator g).field x= -g.field x := by
  simp [outwardGenerator,Generator.field];abel

/-- A full vertical line in a minus-one development is the explicit
centered rotating dilation at signed time −t, for every real t. -/
theorem cover_proper_orbit {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (g : Generator (-1))
    (field : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (q : V)
    (center : (outwardGenerator g).field q=0) (z : V) (t : ℝ) :
    G (z+t • basisVector 2)=properRay (outwardGenerator g) q (G z) (-t) := by
  let Y:=outwardGenerator g
  have reg : ContDiff ℝ 1 g.field :=
    ((contDiff_const.smul contDiff_id).add g.rotation.contDiff).add (contDiff_const (c:=g.translation))
  have actual:=cover_line_orbit g G an field z
  have right (r : ℝ) : HasDerivAt (fun s : ℝ=>properRay Y q (G z) (-s))
      (g.field (properRay Y q (G z) (-r))) r := by
    have h:=(proper_ray_time Y q (G z) center (-r)).2.scomp r (hasDerivAt_id r).neg
    simpa only [Function.comp_def,id_eq,neg_one_smul,Y,outward_generator_field,neg_neg] using h
  apply connected_ode_agreement reg isOpen_univ isPreconnected_univ (s:=0) (mem_univ _)
    (f:=fun s=>G (z+s • basisVector 2)) (g:=fun s=>properRay Y q (G z) (-s)) _
    (fun s _=>actual.2 s) (fun s _=>right s) (mem_univ t)
  simpa only [neg_zero,(proper_ray_time Y q (G z) center 0).1] using actual.1

/-- The ℓ=0 parameter plane inside the three-clock cover. -/
def coverPlaneSlice : (ℝ × ℝ) →L[ℝ] V := LinearMap.toContinuousLinearMap {
  toFun:=fun p=>![p.1,p.2,0]
  map_add':=by intro a b;ext i;fin_cases i <;> simp
  map_smul':=by intro c a;ext i;fin_cases i <;> simp }

/-- The sphere representative of a developed point on the global parameter plane. -/
def properCoverQuotient (G : V → V) (g : Generator (-1)) (q : V) (p : ℝ × ℝ) :=
  unitOrbitFoot (outwardGenerator g) q (G (coverPlaneSlice p))

/-- In the proper case, the orbit foot on the whole cover factors through
the two-parameter section. The Cartesian Euclidean radius of each
representative about q is one, and the section map is C² everywhere. -/
theorem proper_cover_quotient_factor {G : V → V} (an : ∀ z,AnalyticAt ℝ G z) (g : Generator (-1))
    (field : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (q : V)
    (center : (outwardGenerator g).field q=0) (away : ∀ z,G z≠q) :
    (∀ z,unitOrbitFoot (outwardGenerator g) q (G z)=properCoverQuotient G g q (z 0,z 1)) ∧
    ∀ p,ContDiffAt ℝ 2 (properCoverQuotient G g q) p ∧ coneRadius q (properCoverQuotient G g q p)=1 := by
  constructor
  · intro z
    let x:=coverPlaneSlice (z 0,z 1)
    have split : z=x+z 2 • basisVector 2 := by ext i;fin_cases i <;> simp [x,coverPlaneSlice,basisVector]
    calc
      _ = unitOrbitFoot (outwardGenerator g) q (G (x+z 2 • basisVector 2)) := congrArg _ (congrArg G split)
      _ = _ := by rw [cover_proper_orbit an g field q center,unit_orbit_foot_invariant _ _ _ _ (away x)];rfl
  · intro p
    let x:=G (coverPlaneSlice p)
    let Y:=outwardGenerator g
    have data:=unit_orbit_foot_data Y q x center (away _)
    have cs:=((an _).contDiffAt (n:=2)).comp p coverPlaneSlice.contDiff.contDiffAt
    refine ⟨(unit_orbit_foot_smooth Y q x (away _)).comp p cs,?_⟩
    have pos : 0<dot (unitOrbitFoot Y q x-q) (unitOrbitFoot Y q x-q):=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _) (fun h=>data.1 (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h.symm)))
    have exp:=Real.exp_log (Real.sqrt_pos.mpr pos)
    change Real.exp (centeredLogRadius q (unitOrbitFoot Y q x))=coneRadius q (unitOrbitFoot Y q x) at exp
    rw [data.2.1,Real.exp_zero] at exp
    exact exp.symm
end
end Ericksen.OneTwist
