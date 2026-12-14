import Ericksen.TransverseLapseRigidity
import Ericksen.MaterialTranslationDevelopment
import Ericksen.SimilarityMeridianMark

namespace Ericksen.OneTwist
open Filter Topology Set Ericksen.Local Ericksen.Local.Cartesian Ericksen.Plane
  Ericksen.Plane.CylinderModes Ericksen.Frame Ericksen.Phase Ericksen.Compatibility
open scoped ContDiff
noncomputable section

/-- The full adapted metric on (t,x,y), including the residual shift. The first
ruler uses unit weights and the second uses the three re-ordered stretch weights. -/
def adaptedLeafMetric (u v Q : V → ℝ) (d : V) (x A B : V) : ℝ :=
  d 0*Real.exp (2*u x)*A 0*B 0 + d 1*Real.exp (-(2*u x+2*v x))*A 1*B 1 +
    d 2*Real.exp (2*v x)*(A 2+Q x*A 0)*(B 2+Q x*B 0)

/-- Vanishing y derivatives of the three metric data make the same local
coordinate field a Killing field of every constant diagonal rescaling. -/
theorem leaf_translation_kills {u v Q : V → ℝ} {z : V}
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z) (dq : DifferentiableAt ℝ Q z)
    (uy : pd 2 u z=0) (vy : pd 2 v z=0) (qy : pd 2 Q z=0) (d : V) :
    Tilt.kills (adaptedLeafMetric u v Q d) (fun _ => basisVector 2) z := by
  intro A B
  let pack (w : V) : V := ![u w,v w,Q w]
  let read (w : V) : ℝ := d 0*Real.exp (2*w 0)*A 0*B 0 +
    d 1*Real.exp (-(2*w 0+2*w 1))*A 1*B 1 + d 2*Real.exp (2*w 1)*(A 2+w 2*A 0)*(B 2+w 2*B 0)
  have ds : DifferentiableAt ℝ pack z := differentiableAt_pi.mpr (by
    intro i;fin_cases i <;> first | exact du | exact dv | exact dq)
  have dr : DifferentiableAt ℝ read (pack z) := by dsimp [read];fun_prop
  have zero : fderiv ℝ pack z (basisVector 2)=0 := by
    funext i
    have h := (hasFDerivAt_pi'.mp ds.hasFDerivAt i).fderiv
    have eq := DFunLike.congr_fun h (basisVector 2)
    fin_cases i
    · exact eq.symm.trans uy
    · exact eq.symm.trans vy
    · exact eq.symm.trans qy
  have still : along (fun _ => basisVector 2) (fun y => adaptedLeafMetric u v Q d y A B) z=0 := by
    change fderiv ℝ (read ∘ pack) z (basisVector 2)=0
    rw [fderiv_comp z dr ds,ContinuousLinearMap.comp_apply,zero,map_zero]
  rw [still];simp [adaptedLeafMetric]

/-- The mixed and diagonal equations produce the common nonzero coordinate
Killing field on a neighborhood, without assuming a priori y-invariance of N. -/
theorem curvature_common_leaf_killing {u v Q : V → ℝ} {z : V} {G k c h : ℝ}
    (hu : ContDiffAt ℝ ∞ u z) (hv : ContDiffAt ℝ ∞ v z) (hQ : ContDiffAt ℝ ∞ Q z)
    (nz : G≠0) (hk : k≠0) (hc : c≠0)
    (data : ∀ᶠ y in 𝓝 z,lapseCurvatureData u v Q G k c h y) :
    ∀ᶠ y in 𝓝 z, ∀ d : V,Tilt.kills (adaptedLeafMetric u v Q d) (fun _ => basisVector 2) y := by
  have diff {f : V → ℝ} (s : ContDiffAt ℝ ∞ f z) :=
    ((s.of_le (by simp : (1 : WithTop ℕ∞)≤∞)).eventually (by norm_num)).mono
      fun _ hh => hh.differentiableAt le_rfl
  filter_upwards [transverse_lapse_rigidity hu hv hQ nz hk hc data,data,diff hu,diff hv,diff hQ] with y uy eq du dv dq
  exact leaf_translation_kills du dv dq uy eq.2.1 eq.1

/-- In any Cartesian development of a matched full leaf metric, y translation
develops to an actual Euclidean Killing generator nonzero at the marked point. -/
theorem develop_leaf_translation {u v Q : V → ℝ} {d : V} (F : Chart)
    (metric : ∀ᶠ y in 𝓝 F.base.coords, ∀ A B,Tilt.derivativeMetric (placed F) y A B =
      adaptedLeafMetric u v Q d y A B)
    (kills : ∀ᶠ y in 𝓝 F.base.coords,Tilt.kills (adaptedLeafMetric u v Q d) (fun _ => basisVector 2) y) :
    ∃ S : Generator 0,S.field (placed F F.base.coords)≠0 ∧
      ∀ᶠ y in 𝓝 F.base.coords,fderiv ℝ (placed F) y (basisVector 2)=S.field (placed F y) := by
  obtain ⟨S,eq⟩:=develop_local_metric_killing F (fun _ => basisVector 2) (by
    filter_upwards [kills,eventually_eventually_nhds.mpr metric] with y kill near
    refine ⟨differentiableAt_const _,?_⟩
    intro A B
    have der := pd_congr (near.mono fun w e => e A B) 2
    have now := near.self_of_nhds
    change pd 2 _ y+_+_=0
    rw [der,now,now];exact kill A B)
  refine ⟨S,?_,eq⟩
  rw [←eq.self_of_nhds]
  intro zero
  have same := (placed_derivative_injective F F.hasBase) (zero.trans (map_zero _).symm)
  have := congrFun same (2:Fin 3)
  simp [basisVector] at this

/-- Two Euclidean developments of the adapted metrics receive the very same
nonzero Killing field. The shared chart and its curvature equations are inputs. -/
theorem paired_leaf_generators {u v Q : V → ℝ} {G k c h : ℝ} (F J : Chart) (base : J.base.coords=F.base.coords)
    (hu : ContDiffAt ℝ ∞ u F.base.coords) (hv : ContDiffAt ℝ ∞ v F.base.coords)
    (hQ : ContDiffAt ℝ ∞ Q F.base.coords) (nz : G≠0) (hk : k≠0) (hc : c≠0) (d : V)
    (data : ∀ᶠ y in 𝓝 F.base.coords,lapseCurvatureData u v Q G k c h y)
    (meters : ∀ᶠ y in 𝓝 F.base.coords,∀ A B,
      Tilt.derivativeMetric (placed F) y A B=adaptedLeafMetric u v Q (fun _ => 1) y A B ∧
      Tilt.derivativeMetric (placed J) y A B=adaptedLeafMetric u v Q d y A B) :
    ∃ S T : Generator 0,S.field (placed F F.base.coords)≠0 ∧ T.field (placed J J.base.coords)≠0 ∧
      ∀ᶠ y in 𝓝 F.base.coords,fderiv ℝ (placed F) y (basisVector 2)=S.field (placed F y) ∧
        fderiv ℝ (placed J) y (basisVector 2)=T.field (placed J y) := by
  have kill:=curvature_common_leaf_killing hu hv hQ nz hk hc data
  obtain ⟨S,s,hs⟩:=develop_leaf_translation F (meters.mono fun _ eq A B => (eq A B).1)
    (kill.mono fun _ eq => eq (fun _ => 1))
  obtain ⟨T,t,ht⟩:=develop_leaf_translation J (base ▸ meters.mono fun _ eq A B => (eq A B).2)
    (base ▸ kill.mono fun _ eq => eq d)
  rw [base] at ht
  exact ⟨S,T,s,t,hs.and ht⟩

end
end Ericksen.OneTwist
