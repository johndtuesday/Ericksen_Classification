import Ericksen.RuledLeafArea
import Ericksen.RulingLapseHessian
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Phase Ericksen.Plane
open scoped ContDiff
noncomputable section


/-- Every affine ruled parametrization has vanishing second arclength
partial on the entire coordinate germ, for a varying transverse direction. -/
theorem ruled_surface_second {Y : V→V} {C R : ℝ×ℝ→V}
    (sc : ContDiffAt ℝ 1 C (0,0)) (sr : ContDiffAt ℝ 1 R (0,0))
    (g : ∀ᶠ w in 𝓝 (0:V),Y w=C (w 0,w 2)+w 1 • R (w 0,w 2)) :
    ∀ᶠ y in 𝓝 (0:V),pd 1 (pd 1 Y) y=0 := by
  let Q:=(ContinuousLinearMap.proj (0:Fin 3) : V→L[ℝ]ℝ).prod (ContinuousLinearMap.proj 2)
  have lim : Tendsto Q (𝓝 (0:V)) (𝓝 (0,0)):=Q.continuous.continuousAt
  have first : pd 1 Y =ᶠ[𝓝 (0:V)] R ∘ Q:=by
    filter_upwards [lim.eventually (sc.eventually (by decide)),lim.eventually (sr.eventually (by decide)),eventually_eventually_nhds.mpr g] with y rc rr eq
    exact (ruled_surface_partials (rc.differentiableAt (by decide)) (rr.differentiableAt (by decide)) eq).1
  filter_upwards [first.eventuallyEq_nhds,lim.eventually (sr.eventually (by decide))] with y eq rr
  change fderiv ℝ (pd 1 Y) y (basisVector 1)=0
  rw [eq.fderiv_eq,fderiv_comp y (rr.differentiableAt (by decide)) Q.differentiableAt,Q.fderiv,ContinuousLinearMap.comp_apply]
  simp [Q,basisVector]

/-- Integrate a vanishing ruling second derivative twice on a common
two-sided neighborhood. The coefficient and slope are the section value and
the arclength derivative there; both are continuous in the other two labels. -/
theorem ruled_lapse_affine {H : V→ℝ} (sh : ContDiffAt ℝ 2 H 0)
    (zero : ∀ᶠ y in 𝓝 (0:V),pd 1 (pd 1 H) y=0) :
    ∃ a b : ℝ×ℝ→ℝ,ContinuousAt a (0,0) ∧ ContinuousAt b (0,0) ∧
      ∀ᶠ y in 𝓝 (0:V),H y=a (y 0,y 2)+y 1*b (y 0,y 2) := by
  let S (z : ℝ×ℝ):=(![z.1,0,z.2] : V)
  let G (r : ℝ) (y : V):=y+r • basisVector 1
  have s0 : S (0,0)=0:=by ext i; fin_cases i <;> rfl
  have cs : Continuous S:=by apply continuous_pi; intro i; fin_cases i <;> first | exact continuous_fst | exact continuous_snd | exact continuous_const
  have cg : Continuous (fun z : ℝ×V=>G z.1 z.2):=continuous_snd.add (continuous_fst.smul continuous_const)
  have lim : Tendsto (fun z : ℝ×V=>G z.1 z.2) (𝓝 (0,0)) (𝓝 0):=by simpa [G] using cg.tendsto ((0:ℝ),(0:V))
  have ds:=normal_pd_regular (k:=1) sh 1
  have line {f : V→ℝ} {r : ℝ} {y : V} (d : DifferentiableAt ℝ f (G r y)) :
      HasDerivAt (fun t=>f (G t y)) (pd 1 f (G r y)) r:=by
    apply d.hasFDerivAt.comp_hasDerivAt (f:=fun t=>G t y) r
    simpa [G] using ((hasDerivAt_id r).smul_const (basisVector (1:Fin 3))).const_add y
  have flat:=ruling_transport_constant (x:=(0:V)) (H:=fun r y=>pd 1 H (G r y)) (by
    filter_upwards [lim.eventually zero,lim.eventually (ds.eventually (by decide))] with z h s
    simpa only [h] using line (s.differentiableAt (by decide)))
  have affine:=ruling_transport_constant (x:=(0:V)) (H:=fun r y=>H (G r y)-r*pd 1 H y) (by
    filter_upwards [flat,lim.eventually (sh.eventually (by decide))] with z h s
    have eq : pd 1 H (G z.1 z.2)=pd 1 H z.2:=by simpa [G] using h
    simpa [eq] using (line (s.differentiableAt (by decide))).sub ((hasDerivAt_id z.1).mul_const (pd 1 H z.2)))
  have ls : Tendsto S (𝓝 (0,0)) (𝓝 0):=by simpa only [s0] using cs.tendsto (0,0)
  refine ⟨H ∘ S,pd 1 H ∘ S,?_,?_,?_⟩
  · change Tendsto _ _ (𝓝 (H (S (0,0))));rw [s0];exact sh.continuousAt.tendsto.comp ls
  · change Tendsto _ _ (𝓝 (pd 1 H (S (0,0))));rw [s0];exact ds.continuousAt.tendsto.comp ls
  · have q : Tendsto (fun y : V=>(y 0,y 2)) (𝓝 0) (𝓝 (0,0)):= (continuous_apply (0:Fin 3)).continuousAt.prodMk_nhds (continuous_apply (2:Fin 3)).continuousAt
    filter_upwards [((continuous_apply (1:Fin 3)).continuousAt.prodMk_nhds (ls.comp q)).eventually affine] with y h
    have rec : G (y 1) (S (y 0,y 2))=y:=by ext i; fin_cases i <;> simp [S,G,basisVector]
    change H (G (y 1) (S (y 0,y 2)))-y 1*pd 1 H (S (y 0,y 2))=H (G 0 (S (y 0,y 2)))-0*_ at h
    rw [rec,show G 0 (S (y 0,y 2))=S (y 0,y 2) by simp [G],zero_mul,sub_zero] at h
    exact sub_eq_iff_eq_add.mp h

end
end Ericksen.Repeated
