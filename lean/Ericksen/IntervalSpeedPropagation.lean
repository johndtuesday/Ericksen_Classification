import Ericksen.ContinuationPrefix
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Basic

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Metric Topology
open scoped unitInterval NNReal

/-- A common local speed bound on a half-open time interval holds on
every pair in that interval, with the same constant. Neighborhood sizes
may tend to zero at the terminal time. -/
theorem interval_lipschitz_of_local {E : Type*} [PseudoMetricSpace E]
    (F : I → E) (C : ℝ≥0) (T : I)
    (loc : ∀ t<T,∃ U∈𝓝 t,LipschitzOnWith C F U) : LipschitzOnWith C F (Iio T) := by
  have ct : ContinuousOn F (Iio T):=by
    intro t ht
    obtain ⟨U,hu,h⟩:=loc t ht
    exact (h.continuousOn.continuousAt hu).continuousWithinAt
  have bound (a b : I) (hab : a≤b) (hb : b<T) : dist (F b) (F a)≤C*((b:ℝ)-a):=by
    let S:={x : I | dist (F x) (F a) ≤ C*((x:ℝ)-a)}
    have cl : IsClosed (S ∩ Icc a b):=by
      rw [inter_comm]
      exact isClosed_Icc.isClosed_le (fun x hx=>(ct x (lt_of_le_of_lt hx.2 hb)).mono (show Icc a b ⊆ Iio T from fun x hx=>lt_of_le_of_lt hx.2 hb) |>.dist continuousWithinAt_const)
        (continuous_const.mul (continuous_subtype_val.sub continuous_const)).continuousOn
    have ha : a∈S:=by simp [S]
    let A:=(Subtype.val : I → ℝ) '' S
    have image_eq : A ∩ Icc (a:ℝ) b = Subtype.val '' (S ∩ Icc a b):=by
      ext z;constructor
      · rintro ⟨⟨x,hx,rfl⟩,lo,hi⟩;exact ⟨x,⟨hx,lo,hi⟩,rfl⟩
      · rintro ⟨x,⟨hx,lo,hi⟩,rfl⟩;exact ⟨⟨x,hx,rfl⟩,lo,hi⟩
    have closedA : IsClosed (A ∩ Icc (a:ℝ) b):=image_eq ▸ isClosed_Icc.isClosedEmbedding_subtypeVal.isClosedMap _ cl
    suffices finish : (b:ℝ)∈A by
      obtain ⟨t,ht,eq⟩:=finish
      exact (Subtype.ext eq : t=b) ▸ ht
    apply closedA.mem_of_ge_of_forall_exists_gt ⟨a,ha,rfl⟩ hab
    rintro _ ⟨⟨x,hx,rfl⟩,ax,xb⟩
    obtain ⟨U,hu,h⟩:=loc x (xb.trans hb)
    obtain ⟨ε,hε,inside⟩:=Metric.mem_nhds_iff.mp hu
    let y : I:=⟨min (b:ℝ) (x+ε/2),le_min b.2.1 (by linarith [x.2.1]),(min_le_left ..).trans b.2.2⟩
    have xy : x<y:=lt_min (show (x:ℝ)<b from xb) (by linarith)
    have yb : y≤b:=show min (b:ℝ) (x+ε/2)≤b from min_le_left ..
    have dd : dist y x=(y:ℝ)-x:=abs_of_nonneg (sub_nonneg.mpr (show (x:ℝ)≤y from xy.le))
    have inBall : y∈ball x ε:=by
      rw [mem_ball,dd];have : (y:ℝ)≤x+ε/2:=min_le_right ..;linarith
    have step:=h.dist_le_mul y (inside inBall) x (mem_of_mem_nhds hu)
    rw [dd] at step
    refine ⟨(y:ℝ),⟨y,?_,rfl⟩,xy,yb⟩
    change dist (F x) (F a)≤C*((x:ℝ)-a) at hx
    change dist (F y) (F a)≤C*((y:ℝ)-a)
    calc
      _≤dist (F y) (F x)+dist (F x) (F a):=dist_triangle .. 
      _≤C*((y:ℝ)-x)+C*((x:ℝ)-a):=add_le_add step hx
      _=_:=by ring
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  rcases le_total b a with h|h
  · rw [show dist a b=(a:ℝ)-b from abs_of_nonneg (sub_nonneg.mpr h)];exact bound b a h ha
  · rw [dist_comm (F a),dist_comm a]
    rw [show dist b a=(b:ℝ)-a from abs_of_nonneg (sub_nonneg.mpr h)];exact bound a b h hb
end
end Ericksen.Plane.Dilation
