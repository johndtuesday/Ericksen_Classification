import Ericksen.RealSignProjection

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Polynomial SignType

/-- A nonzero continuous real function has a single sign on an open interval. -/
theorem sign_constant_on_interval {a b : ℝ} {f : ℝ→ℝ} (ct : ContinuousOn f (Ioo a b))
    (nz : ∀ t∈Ioo a b,f t≠0) {u v : ℝ} (hu : u∈Ioo a b) (hv : v∈Ioo a b) : sign (f u)=sign (f v) := by
  have no (u v : ℝ) (hu : u∈Ioo a b) (hv : v∈Ioo a b) (neg : f u<0) (pos : 0<f v) : False:=by
    obtain ⟨s,hs,z⟩:=isPreconnected_Ioo.intermediate_value hu hv ct (show (0:ℝ)∈Icc (f u) (f v) from ⟨neg.le,pos.le⟩)
    exact nz s hs z
  rcases lt_or_gt_of_ne (nz u hu) with neg|pos <;> rcases lt_or_gt_of_ne (nz v hv) with neg'|pos'
  · rw [sign_neg neg,sign_neg neg']
  · exact (no u v hu hv neg pos').elim
  · exact (no v u hv hu neg' pos).elim
  · rw [sign_pos pos,sign_pos pos']

/-- Adjacent zeros bracket any nonzero point between two endpoint zeros.
The constructed open interval is free of zeros, with no simple-root assumption. -/
theorem bracketing_fiber_roots (H : Polynomial ℝ) {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1)
    (left : H.eval (-1)=0) (right : H.eval 1=0) (atx : H.eval x≠0) :
    ∃ a b : ℝ,-1≤a ∧ b≤1 ∧ x∈Ioo a b ∧ H.eval a=0 ∧ H.eval b=0 ∧ ∀ s∈Ioo a b,H.eval s≠0 := by
  have closed : IsClosed {t | H.eval t=0}:=isClosed_eq H.continuous continuous_const
  obtain ⟨a,⟨ha,za⟩,maxA⟩:=(isCompact_Icc (a:=(-1:ℝ)) (b:=x)).inter_right closed |>.exists_isMaxOn
    (show (Icc (-1:ℝ) x ∩ {t | H.eval t=0}).Nonempty from ⟨-1,⟨le_rfl,hx.1.le⟩,left⟩) continuous_id.continuousOn
  obtain ⟨b,⟨hb,zb⟩,minB⟩:=(isCompact_Icc (a:=x) (b:=(1:ℝ))).inter_right closed |>.exists_isMinOn
    (show (Icc x (1:ℝ) ∩ {t | H.eval t=0}).Nonempty from ⟨1,⟨hx.2.le,le_rfl⟩,right⟩) continuous_id.continuousOn
  have ax : a<x:=lt_of_le_of_ne ha.2 (fun eq=>atx (eq ▸ za))
  have xb : x<b:=lt_of_le_of_ne hb.1 (fun eq=>atx (eq ▸ zb))
  refine ⟨a,b,ha.1,hb.2,⟨ax,xb⟩,za,zb,fun s hs z=>?_⟩
  rcases le_total s x with h|h
  · exact not_le.mpr hs.1 (maxA ⟨⟨ha.1.trans hs.1.le,h⟩,z⟩)
  · exact not_le.mpr hs.2 (minB ⟨⟨h,hs.2.le.trans hb.2⟩,z⟩)

/-- All signs in a bounded fiber can be sampled at a zero of the wall
polynomial or its derivative. Multiple roots, constant tests and identically
zero tests are allowed. -/
theorem bounded_fiber_sign_sample {ι : Type} (F : Finset ι) (f : ι→Polynomial ℝ)
    (H : Polynomial ℝ) (endL : H.eval (-1)=0) (endR : H.eval 1=0)
    (walls : ∀ i∈F,f i≠0 → ∀ s,(f i).eval s=0 → H.eval s=0)
    {x : ℝ} (hx : x∈Ioo (-1:ℝ) 1) :
    ∃ t∈Ioo (-1:ℝ) 1,(H*H.derivative).eval t=0 ∧ ∀ i∈F,sign ((f i).eval t)=sign ((f i).eval x) := by
  by_cases root : H.eval x=0
  · exact ⟨x,hx,by simp [root],fun _ _=>rfl⟩
  obtain ⟨a,b,pa,pb,hx',za,zb,free⟩:=bracketing_fiber_roots H hx endL endR root
  obtain ⟨t,ht,crit⟩:=exists_hasDerivAt_eq_zero (hx'.1.trans hx'.2) H.continuous.continuousOn
    (za.trans zb.symm) (fun s _=>H.hasDerivAt s)
  refine ⟨t,⟨lt_of_le_of_lt pa ht.1,lt_of_lt_of_le ht.2 pb⟩,by simp [crit],fun i hi=>?_⟩
  by_cases zero : f i=0
  · simp [zero]
  · exact sign_constant_on_interval (f i).continuous.continuousOn
      (fun s hs z=>free s hs (walls i hi zero s z)) ht hx'

/-- The rational map from the open interval onto the whole real line is
surjective. Its inverse can be found by the intermediate value theorem for
a quadratic with endpoint values minus and plus one. -/
theorem bounded_parameter_surjective (x : ℝ) : ∃ t∈Ioo (-1:ℝ) 1,t/(1-t^2)=x := by
  let f:=fun t : ℝ=>x*t^2+t-x
  have ct : Continuous f:=by dsimp [f];fun_prop
  have left : f (-1)= -1:=by dsimp [f];ring
  have right : f 1=1:=by dsimp [f];ring
  obtain ⟨t,ht,zero⟩:=intermediate_value_Icc (show (-1:ℝ)≤1 by norm_num) ct.continuousOn
    (show (0:ℝ)∈Icc (f (-1)) (f 1) by rw [left,right];constructor <;> norm_num)
  have lo : -1<t:=lt_of_le_of_ne ht.1 (fun eq=>by rw [←eq,left] at zero;norm_num at zero)
  have hi : t<1:=lt_of_le_of_ne ht.2 (fun eq=>by rw [eq,right] at zero;norm_num at zero)
  have den : 0<1-t^2:=by nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+t by linarith)]
  refine ⟨t,⟨lo,hi⟩,(div_eq_iff den.ne').mpr ?_⟩
  dsimp [f] at zero;linarith

end
end Ericksen.Plane.Dilation
