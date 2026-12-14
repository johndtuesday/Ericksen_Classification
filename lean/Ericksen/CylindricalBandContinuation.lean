import Ericksen.AngularHalfspaceChart
import Ericksen.CylinderRadiusContinuation

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame
open scoped ContDiff
noncomputable section

/-- Squared transverse radius of the cylindrical source, for every real
parameter including zero. -/
theorem cylindrical_source_square (t:V) : transverseSquare (F3.source t)=(t 0)^2 := by
  dsimp [transverseSquare,F3.source,cyl];linear_combination (t 0)^2*(Real.sin_sq_add_cos_sq (t 1))

/-- A fixed angular half-space carries a connected parameter image of a
convex Cartesian region. An F3 seed in this band determines the same formula
at every positive-radius parameter in the band, in the original poses. -/
theorem cylinder_halfspace_continuation {c : Chart} (g h : Motion) {A C k δ a b m : ℝ}
    (vol : A*(k*b-δ*a)=1) {U : Set V} (cv : Convex ℝ U) {v : V}
    (regular : ∀ t:V,F3.source t∈U → 0<t 0 → 0<A*(t 0)^2+C)
    (an : ∀ x∈U,AnalyticAt ℝ (placed c) (g.act x))
    (sv : F3.source v∈U) (pv : 0<v 0) (av : |v 1-m|<Real.pi/2)
    (seed : let f:=Family.cylinderCylinder A C k δ a b vol
      ∀ᶠ t in 𝓝 v,placed c (g.act (f.source t))=h.act (f.current t)) :
    let f:=Family.cylinderCylinder A C k δ a b vol
    ∀ t:V,F3.source t∈U → 0<t 0 → |t 1-m|<Real.pi/2 →
      placed c (g.act (f.source t))=h.act (f.current t) := by
  intro f
  let H:={x:V | 0<transverseFrame m x 0}
  let T:=halfspaceReading m '' (U∩H)
  obtain ⟨ch,ct,rad⟩:=halfspace_reading_chart m
  have conn : IsPreconnected T:=((cv.inter ch).isPreconnected).image _ (ct.mono inter_subset_right)
  have inside {t:V} (ht:F3.source t∈U) (pr:0<t 0) (ang:|t 1-m|<Real.pi/2) : t∈T:=by
    have band:=abs_lt.mp ang
    have pos : 0<Real.cos (t 1-m):=Real.cos_pos_of_mem_Ioo band
    refine ⟨F3.source t,⟨ht,?_⟩,(halfspace_reading_inverse m).2 t pr ⟨by linarith [Real.pi_pos,band.1],by linarith [Real.pi_pos,band.2]⟩⟩
    change 0<transverseFrame m (cyl _ _ _) 0
    rw [(transverse_frame_return m).1];exact mul_pos pr pos
  have src {t:V} (ht:t∈T) : F3.source t∈U ∧ 0<t 0:=by
    obtain ⟨x,⟨hx,h⟩,rfl⟩:=ht
    exact ⟨by rw [(halfspace_reading_inverse m).1];exact hx,rad x h⟩
  have all:=regular_family_continuation c f g h conn (inside sv pv av)
    (fun t ht=>⟨(src ht).2,regular t (src ht).1 (src ht).2⟩)
    (fun t ht=>an _ (src ht).1) seed
  exact fun t ht pr ang=>all t (inside ht pr ang)

/-- A regular seed can be moved a small distance in angle so that the
target representative, even at the opposite meridian, and the new seed lie
strictly inside a common angular half-space. -/
theorem seed_and_mark_halfspace {W : Set V} {v : V} (hood : W∈𝓝 v) (θ : ℝ)
    (band : |θ-v 1|≤Real.pi) :
    ∃ (u : V) (m : ℝ),u∈W ∧ |u 1-m|<Real.pi/2 ∧ |θ-m|<Real.pi/2 := by
  let seed (s:ℝ):V:=![v 0,v 1+s*(θ-v 1),v 2]
  have c : Continuous seed:=by apply continuous_pi;intro i;fin_cases i <;> dsimp [seed] <;> fun_prop
  have zero : seed 0=v:=by ext i;fin_cases i <;> simp [seed]
  have near:=c.continuousAt.eventually (zero.symm ▸ hood)
  obtain ⟨s,⟨mem,hs⟩,small⟩:=((near.and (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ)))).exists
  have gap : |θ-seed s 1|<Real.pi:=by
    change |θ-(v 1+s*(θ-v 1))|<_
    rw [show θ-(v 1+s*(θ-v 1))=(1-s)*(θ-v 1) by ring,abs_mul,abs_of_pos (by linarith : 0<1-s)]
    calc (1-s)*|θ-v 1|≤(1-s)*Real.pi:=mul_le_mul_of_nonneg_left band (by linarith)
         _<Real.pi:=by have p:=mul_pos (show 0<s from small) Real.pi_pos;nlinarith
  have d:=abs_lt.mp gap
  refine ⟨seed s,(θ+seed s 1)/2,mem,abs_lt.mpr ⟨by linarith [d.1,d.2],by linarith [d.1,d.2]⟩,
    abs_lt.mpr ⟨by linarith [d.1,d.2],by linarith [d.1,d.2]⟩⟩
end
end Ericksen.Variable
