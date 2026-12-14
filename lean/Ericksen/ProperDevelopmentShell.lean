import Ericksen.AnnularDevelopmentEstimate
import Ericksen.MarkedPhysicalSphereCover
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Phase Ericksen.Plane Ericksen.Plane.CylinderModes Ericksen.Plane.Dilation Ericksen.Phase.KillingFlow
open scoped ContDiff
noncomputable section

/-- Regard a whole-cover development missing its center as a genuine
map into punctured Cartesian space, retaining the whole source. -/
def centeredDevelopment (G : V → V) (q : V) (away : ∀ z,G z≠q) (z : V) : {x : V // x≠q} :=
  ⟨G z,away z⟩

/-- A continuous left inverse on punctured space is impossible when
every first-coordinate value meets the unit sphere about q. Its first
coordinate would map that compact sphere continuously onto ℝ. -/
theorem unit_shell_forbids_left_inverse (G : V → V) (q : V) (away : ∀ z,G z≠q)
    (shell : ∀ r : ℝ,∃ z,z 0=r ∧ dot (G z-q) (G z-q)=1)
    (s : {x : V // x≠q} → V) (ct : Continuous s) (left : Function.LeftInverse s (centeredDevelopment G q away)) : False := by
  let U:={v : V // dot v v=1}
  let j (v : U) : {x : V // x≠q}:=⟨q+v.val,by
    intro e;have hz : v.val=0:=add_eq_left.mp e
    have h:=v.property;rw [hz] at h;norm_num [dot] at h⟩
  have cj : Continuous j:=Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
  let f (v : U):=s (j v) 0
  have cf : Continuous f:=(continuous_apply 0).comp (ct.comp cj)
  have onto : Function.Surjective f := by
    intro r;obtain ⟨z,hz,h⟩:=shell r
    let v : U:=⟨G z-q,h⟩
    have eq : j v=centeredDevelopment G q away z:=Subtype.ext (by change q+(G z-q)=G z;abel)
    exact ⟨v,(congrFun (show s (j v)=z from eq ▸ left z) 0).trans hz⟩
  letI : CompactSpace U:=isCompact_iff_compactSpace.mp (compact_spin_level 1)
  have compact:=isCompact_range cf
  rw [onto.range_eq] at compact
  exact noncompact_univ ℝ compact

/-- Each complete vertical line of a proper development meets the centered
unit sphere with its first two cover coordinates unchanged. -/
theorem proper_vertical_unit_shell {G : V → V} (an : ∀ z,AnalyticAt ℝ G z)
    (g : Generator (-1)) (q : V) (center : (outwardGenerator g).field q=0)
    (away : ∀ z,G z≠q) (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) (p : ℝ × ℝ) :
    ∃ z : V,z 0=p.1 ∧ z 1=p.2 ∧ dot (G z-q) (G z-q)=1 := by
  let y:=coverPlaneSlice p
  let t:=centeredLogRadius q (G y)
  have e:=cover_proper_orbit an g vert q center y t
  have h:=(proper_cover_quotient_factor an g vert q center away).2 p |>.2
  change Real.sqrt (dot (properCoverQuotient G g q p-q) (properCoverQuotient G g q p-q))=1 at h
  change G (y+t • basisVector 2)=properCoverQuotient G g q p at e
  refine ⟨y+t • basisVector 2,by simp [y,coverPlaneSlice,basisVector],by simp [y,coverPlaneSlice,basisVector],?_⟩
  rw [e,←Real.sq_sqrt (cartesian_energy_nonneg _),h,one_pow]

/-- The marked proper development cannot cover punctured Euclidean space:
simple connectivity supplies the left inverse that the compact shell forbids. -/
theorem proper_development_not_covering {G : V → V} (an : ∀ z,AnalyticAt ℝ G z)
    (g : Generator (-1)) (q : V) (center : (outwardGenerator g).field q=0)
    (away : ∀ z,G z≠q) (vert : ∀ z,fderiv ℝ G z (basisVector 2)=g.field (G z)) :
    ¬IsCoveringMap (centeredDevelopment G q away) := by
  intro cov
  let U:={x : V // x≠q}
  let f:=centeredDevelopment G q away
  letI : SimplyConnectedSpace U:=punctured_cartesian_simply_connected q
  letI : LocPathConnectedSpace U:=(show IsOpen {x : V|x≠q} from isOpen_ne).locPathConnectedSpace
  obtain ⟨s,⟨mark,sec⟩,_⟩:=cov.existsUnique_continuousMap_lifts (ContinuousMap.id U) (f 0) 0 rfl
  have left : s ∘ f=id:=cov.eq_of_comp_eq (s.continuous.comp cov.continuous) continuous_id
    (by funext v;exact congrFun sec (f v)) 0 mark
  apply unit_shell_forbids_left_inverse G q away _ s s.continuous (congrFun left)
  intro r;obtain ⟨z,e,_,unit⟩:=proper_vertical_unit_shell an g q center away vert (r,0)
  exact ⟨z,e,unit⟩
end
end Ericksen.OneTwist
