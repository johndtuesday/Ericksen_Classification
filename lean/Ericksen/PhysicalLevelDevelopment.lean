import Ericksen.InverseDirectorMetric
import Ericksen.PhysicalDirectorTwist

namespace Ericksen.Variable
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Phase Ericksen.Plane Ericksen.Frame Ericksen.Repeated
open scoped ContDiff
noncomputable section

/-- B.6 physical input, stated on the actual current domain. The repeated
eigenvalue u is positive and regular at z, and the divergence of the spatial
strain has a scalar coefficient depending only on u. -/
def repeatedDirectorPatch (c : Chart) (u : V → ℝ) (m : V → V) (p : ℝ → ℝ) (z : V) : Prop :=
  z∈c.target ∧ ContDiffAt ℝ ∞ u z ∧ ContDiffAt ℝ ∞ m z ∧ invariantGradient u z≠0 ∧
  ∀ᶠ y in 𝓝 z,0<u y ∧ u y≠1 ∧ dot (m y) (m y)=1 ∧ dot (m y) (invariantGradient u y)=0 ∧
    spatialB c y=axialTensor (u y) ((u y)⁻¹^2-u y) (m y) ∧ divergence (spatialB c) y=p (u y) • invariantGradient u y

/-- The two scalar force equations used to construct the director coordinates
follow on the germ from the measured repeated-normal tensor and force profile. -/
theorem repeated_patch_director_law {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    ∀ᶠ y in 𝓝 z,dot (m y) (m y)=1 ∧ dot (m y) (invariantGradient u y)=0 ∧ (jac m y).trace=0 ∧
      fderiv ℝ m y (m y)=((p (u y)-1)/((u y)⁻¹^2-u y)) • invariantGradient u y := by
  obtain ⟨_,su,sm,_,law⟩:=patch
  filter_upwards [eventually_eventually_nhds.mpr law,
    (su.of_le (show (1 : WithTop ℕ∞)≤∞ by decide)).eventually (by decide),
    (sm.of_le (show (1 : WithTop ℕ∞)≤∞ by decide)).eventually (by decide)] with y l du dm
  obtain ⟨pos,dist,unit,tan,_,force⟩:=l.self_of_nhds
  exact ⟨unit,tan,repeated_director_force_split (du.differentiableAt (by decide)) (dm.differentiableAt (by decide)) pos dist
    (l.mono fun _ h=>h.2.2.1) tan (l.mono fun _ h=>h.2.2.2.2.1) force⟩

/-- The constructed B.7 chart and actual inverse placement give both
adapted Gram systems and both B.8 shift rates on the same neighborhood. -/
theorem physical_level_developments {c : Chart} {u : V → ℝ} {m : V → V} {p : ℝ → ℝ} {z : V}
    (patch : repeatedDirectorPatch c u m p z) :
    let b : V:=![0,0,u z]
    ∃ X : PartialHomeomorph V V,b∈X.source ∧ X b=z ∧ ContDiffAt ℝ ∞ X b ∧ ContDiffAt ℝ ∞ X.symm z ∧
      let Y:=inverseCoord c ∘ X
      let G:=fun t=>Real.sqrt (dot (invariantGradient u (X t)) (invariantGradient u (X t)))
      let A:=fun t=>dot (pd 0 (X : V → V) t) (pd 2 (X : V → V) t)
      let D:=fun t=>dot (pd 1 (X : V → V) t) (pd 2 (X : V → V) t)
      ContDiffAt ℝ ∞ Y b ∧ ContDiffAt ℝ ∞ G b ∧ ContDiffAt ℝ ∞ A b ∧ ContDiffAt ℝ ∞ D b ∧ 0<G b ∧
      adaptedLeafGram X G A D (fun _=>1) (fun _=>1) b ∧ adaptedLeafGram Y G A D (fun s=>s^2) (fun s=>s⁻¹) b ∧
      ∀ᶠ t in 𝓝 b,u (X t)=t 2 ∧ pd 0 (X : V → V) t=m (X t) ∧ pd 1 (X : V → V) t=crossProduct (invariantGradient u (X t)) (m (X t)) ∧
        (jac X t).det=1 ∧ pd 0 A t=(p (t 2)-1)/((t 2)⁻¹^2-t 2) ∧ pd 1 A t=dot (m (X t)) (directorCurl m (X t)) := by
  intro b
  have law:=repeated_patch_director_law patch
  obtain ⟨hz,su,sm,reg,meas⟩:=patch
  let q:=fun s : ℝ=>(p s-1)/(s⁻¹^2-s)
  obtain ⟨_,_,_,X,hb,mark,sx,si,flow⟩:=physical_director_twist (q:=q) su sm reg law
  have lim : Tendsto X (𝓝 b) (𝓝 z) := mark ▸ sx.continuousAt.tendsto
  have back (y) (hy : y∈c.target) : ContDiffAt ℝ ∞ (inverseCoord c) y := c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)
  have regX:=(sx.of_le (show (1 : WithTop ℕ∞)≤∞ by decide)).eventually (by decide)
  have dotSm {f h : V → V} {x : V} (sf : ContDiffAt ℝ ∞ f x) (sh : ContDiffAt ℝ ∞ h x) :
      ContDiffAt ℝ ∞ (fun t=>dot (f t) (h t)) x := by
    simpa only [Function.comp_apply,lower_apply,axisForm_apply] using (lower.contDiff.contDiffAt.comp x sf).clm_apply sh
  have dp (i : Fin 3) : ContDiffAt ℝ ∞ (pd i (X : V → V)) b := (sx.fderiv_right (by simp)).clm_apply contDiffAt_const
  have gX := ((show ContDiffAt ℝ ∞ (invariantGradient u) (X b) from mark.symm ▸ (director_fields_smooth su sm).1).comp b sx)
  have positive : 0<dot (invariantGradient u (X b)) (invariantGradient u (X b)) := by
    rw [mark];exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
      (fun h=>reg (dotProduct_self_eq_zero.mp h.symm))
  obtain ⟨gx,gy⟩:=physical_adapted_grams (X:=(X : V → V)) (m:=m) (u:=u) (z:=b) (f:=inverseCoord c)
    (by filter_upwards [regX,lim.eventually (c.openTarget.mem_nhds hz)] with t r h; exact ⟨r.differentiableAt (by decide),(back _ h).differentiableAt (by decide)⟩)
    (flow.mono fun _ h=>⟨h.1,h.2.1,h.2.2.1⟩) (by
      filter_upwards [lim.eventually meas,lim.eventually (c.openTarget.mem_nhds hz)] with t h ht
      exact ⟨h.2.2.1,h.2.2.2.1,physical_inverse_director_metric c ht h.1.ne' h.2.2.1 h.2.2.2.2.1⟩)
  exact ⟨X,hb,mark,sx,si,((back _ (mark.symm ▸ hz)).comp b sx),(dotSm gX gX).sqrt positive.ne',
    dotSm (dp 0) (dp 2),dotSm (dp 1) (dp 2),Real.sqrt_pos.mpr positive,gx,gy,flow⟩

end
end Ericksen.Variable
