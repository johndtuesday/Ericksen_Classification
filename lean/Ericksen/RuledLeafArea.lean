import Ericksen.BasedRulingSeedPatch
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- Differentiate a ruled parametrization on a genuine open coordinate
neighborhood. The transverse derivative includes the change of direction. -/
theorem ruled_surface_partials {Y : V→V} {C R : ℝ×ℝ→V} {y : V}
    (sc : DifferentiableAt ℝ C (y 0,y 2)) (sr : DifferentiableAt ℝ R (y 0,y 2))
    (g : ∀ᶠ w in 𝓝 y,Y w=C (w 0,w 2)+w 1 • R (w 0,w 2)) :
    pd 1 Y y=R (y 0,y 2) ∧ pd 2 Y y=fderiv ℝ C (y 0,y 2) (0,1)+y 1 • fderiv ℝ R (y 0,y 2) (0,1) := by
  let pr (i : Fin 3) : V→L[ℝ]ℝ:=ContinuousLinearMap.proj i
  let Q:=(pr 0).prod (pr 2)
  have jet:= (sc.hasFDerivAt.comp y Q.hasFDerivAt).add ((pr 1).hasFDerivAt.smul (sr.hasFDerivAt.comp y Q.hasFDerivAt))
  have d:=jet.congr_of_eventuallyEq (show Y =ᶠ[𝓝 y] _ from g)
  constructor <;> unfold pd <;> rw [d.fderiv] <;> simp [Q,pr,basisVector]

/-- For a unit ruling the transverse component in the complementary
principal direction gives the actual Gram area. Immersion makes it nonzero. -/
theorem ruled_transverse_area {Y : V→V} {y : V} {e : Fin 3→V} (fr : gram e (fun _=>1))
    (rank : Function.Injective (fderiv ℝ Y y)) (dr : pd 1 Y y=e 0)
    (tan : dot (e 2) (pd 2 Y y)=0) :
    let S:=pd 2 Y y; let A:=dot S (e 1)
    A≠0 ∧ A^2=dot S S*dot (pd 1 Y y) (pd 1 Y y)-(dot S (pd 1 Y y))^2 := by
  intro S A
  have zero : dot S (e 2)=0:=(dotProduct_comm ..).trans tan
  have dec : S=dot S (e 0) • e 0+A • e 1:=by simpa only [zero,zero_smul,add_zero] using ruling_frame_expansion fr S
  constructor
  · intro h
    rw [h,zero_smul,add_zero,←dr] at dec
    have eq : fderiv ℝ Y y (basisVector 2)=fderiv ℝ Y y (dot S (pd 1 Y y) • basisVector 1):=by rw [map_smul];exact dec
    simpa [basisVector] using congrFun (rank eq) 2
  · rw [dr,show dot (e 0) (e 0)=1 from fr 0 0,mul_one]
    have sq : dot S S=dot S (e 0)*dot S (e 0)+A*A:=by
      change dotProduct S S=_
      conv_lhs => rhs; rw [dec]
      rw [dotProduct_add,dotProduct_smul,dotProduct_smul]; rfl
    rw [sq]; ring

/-- The positive area density of the coordinate parallelogram, computed
from the two physical leaf partials by their Gram determinant. -/
def ruledLeafArea (Y : V→V) (y : V) : ℝ :=
  Real.sqrt (dot (pd 2 Y y) (pd 2 Y y)*dot (pd 1 Y y) (pd 1 Y y)-(dot (pd 2 Y y) (pd 1 Y y))^2)

/-- Recover the positive Gram area as an affine function of arclength on
one full neighborhood. The transverse sign is selected once at the mark. -/
theorem ruled_area_affine {Y : V→V} {C : ℝ×ℝ→V} {e : Fin 3→V→V}
    (sy : ContDiffAt ℝ 2 Y 0) (rank : Function.Injective (fderiv ℝ Y 0))
    (sc : ContDiffAt ℝ 2 C (0,0)) (se : ∀ i,ContDiffAt ℝ 2 (e i) (C (0,0)))
    (g : ∀ᶠ y in 𝓝 (0:V),let q:=C (y 0,y 2)
      Y y=q+y 1 • e 0 q ∧ (∀ i,e i (Y y)=e i q) ∧ dot (e 2 (Y y)) (pd 2 Y y)=0 ∧ gram (fun i=>e i (Y y)) (fun _=>1)) :
    ∃ a b : ℝ×ℝ→ℝ,ContinuousAt a (0,0) ∧ ContinuousAt b (0,0) ∧
      ∀ᶠ y in 𝓝 (0:V),0<ruledLeafArea Y y ∧ ruledLeafArea Y y=a (y 0,y 2)+y 1*b (y 0,y 2) ∧ pd 1 Y y=e 0 (Y y) := by
  let R:=e 0 ∘ C
  let T:=e 1 ∘ C
  let Q (y : V):=(y 0,y 2)
  have cq : ContinuousAt Q 0:=(continuous_apply (0:Fin 3)).continuousAt.prodMk (continuous_apply (2:Fin 3)).continuousAt
  have sr : ContDiffAt ℝ 2 R (0,0):=(se 0).comp _ sc
  have st : ContinuousAt T (0,0):=((se 1).comp _ sc).continuousAt
  let a (q : ℝ×ℝ):=dot (fderiv ℝ C q (0,1)) (T q)
  let b (q : ℝ×ℝ):=dot (fderiv ℝ R q (0,1)) (T q)
  have ct (F : ℝ×ℝ→V) (sf : ContDiffAt ℝ 2 F (0,0)) :
      ContinuousAt (fun q=>dot (fderiv ℝ F q (0,1)) (T q)) (0,0):=by
    have cd:=(sf.fderiv_right (m:=1) (by decide)).clm_apply (contDiffAt_const (c:=((0:ℝ),(1:ℝ))))
    have term (i : Fin 3):=(continuousAt_pi.mp cd.continuousAt i).mul (continuousAt_pi.mp st i)
    simpa only [dot,Fin.sum_univ_three] using ((term 0).add (term 1)).add (term 2)
  have ca : ContinuousAt a (0,0):=ct C sc
  have cb : ContinuousAt b (0,0):=ct R sr
  let A (y : V):=a (Q y)+y 1*b (Q y)
  have cA : ContinuousAt A 0:=((show ContinuousAt a (Q 0) from ca).comp cq).add ((continuous_apply (1:Fin 3)).continuousAt.mul ((show ContinuousAt b (Q 0) from cb).comp cq))
  have raw : ∀ᶠ y in 𝓝 (0:V),A y≠0 ∧ ruledLeafArea Y y=|A y| ∧ pd 1 Y y=e 0 (Y y) := by
    filter_upwards [g,eventually_eventually_nhds.mpr (g.mono fun _ h=>h.1),cq.tendsto.eventually (sc.eventually (by decide)),
      cq.tendsto.eventually (sr.eventually (by decide)),clock_chart_immersion (sy.of_le (by decide)) rank] with y h eq rc rr inj
    have pair:=ruled_surface_partials (R:=R) (rc.differentiableAt (by decide)) (rr.differentiableAt (by decide)) eq
    have dr : pd 1 Y y=e 0 (Y y):=pair.1.trans (h.2.1 0).symm
    have ⟨nz,sq⟩:=ruled_transverse_area h.2.2.2 inj dr h.2.2.1
    have sign : dot (pd 2 Y y) (e 1 (Y y))=A y:=by
      rw [pair.2,h.2.1 1]; change dotProduct (_+_) _=_
      rw [add_dotProduct,smul_dotProduct]; rfl
    rw [sign] at nz sq
    exact ⟨nz,by rw [ruledLeafArea,←sq,Real.sqrt_sq_eq_abs],dr⟩
  rcases lt_or_gt_of_ne raw.self_of_nhds.1 with neg|pos
  · refine ⟨-a,-b,ca.neg,cb.neg,?_⟩
    filter_upwards [raw,cA.eventually_lt continuousAt_const neg] with y h n
    rw [h.2.1,abs_of_neg n]; refine ⟨neg_pos.mpr n,?_,h.2.2⟩
    change -(a (Q y)+y 1*b (Q y))= -a (Q y)+y 1*(-b (Q y)); ring
  · refine ⟨a,b,ca,cb,?_⟩
    filter_upwards [raw,continuousAt_const.eventually_lt cA pos] with y h p
    exact ⟨h.2.1.symm ▸ abs_pos.mpr h.1,h.2.1.trans (abs_of_pos p),h.2.2⟩

end
end Ericksen.Repeated
