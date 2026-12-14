import Ericksen.SimilarityReadingWeights

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior
open scoped ContDiff

/-- An actual matched similarity differentiates every measured state entry with its own
negative weight times the common rate. The nine, six and two slots have weights 1, 2 and 3. -/
theorem physical_similarity_state_weights {d : V} (f : BasedFrame d) {k : ℝ} (s t : Generator k)
    (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (push : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x)) :
    fderiv ℝ (chartMeridianState f) f.point (t.field f.point)=(-k) • euler f.state := by
  let E:=eigenFrame d f.axes
  let B:=measured E d
  obtain ⟨U,m,_,_,H⟩:=f.system pos inj
  have near:=physical_similarity_bracket_germ f s t pos inj push
  have bfix : ∀ᶠ z in 𝓝 f.point,∀ a,along t.field (fun w=>B w a) z=(-k)*B z a := by
    filter_upwards [H.op.mem_nhds m,eventually_eventually_nhds.mpr near] with z hz localLaw
    intro a
    let p:=unpack (m:=3) (n:=3) a
    let X:=bracket (E (lo p.1)) (E (hi p.1))
    have reg (i) : ContDiffAt ℝ 2 (E i) z:=(H.he _ hz i).of_le (by decide)
    have smX : ContDiffAt ℝ 1 X z:=(reg _).lieBracket_vectorField (reg _) (by decide)
    have cx:=similarity_bracket_weight t (E (lo p.1)) (E (hi p.1)) z (reg _) (reg _)
      (localLaw.mono fun _ h=>h _) (localLaw.mono fun _ h=>h _)
    have eq:=similarity_bracket_dot t X (E p.2) z (smX.differentiableAt le_rfl) ((reg _).differentiableAt (by decide)) cx (localLaw.self_of_nhds p.2)
    change fderiv ℝ (fun w=>dot (X w) (E p.2 w)/d p.2) z (t.field z)= -k*(dot (X z) (E p.2 z)/d p.2)
    have df : DifferentiableAt ℝ (fun w=>dot (X w) (E p.2 w)) z:=by
      apply DifferentiableAt.sum;intro i _
      exact (differentiableAt_pi.mp (smX.differentiableAt le_rfl) i).mul (differentiableAt_pi.mp ((reg _).differentiableAt (by decide)) i)
    simp only [div_eq_mul_inv,fderiv_mul_const df,ContinuousLinearMap.smul_apply,smul_eq_mul]
    change _ * along t.field (fun w=>dot (X w) (E p.2 w)) z=_
    rw [eq];ring
  have qfix : ∀ᶠ z in 𝓝 f.point,∀ a,along t.field (fun w=>qValue E B w a) z= -(2*k)*qValue E B z a := by
    filter_upwards [H.op.mem_nhds m,near,eventually_eventually_nhds.mpr bfix] with z hz c fix
    intro a
    apply (by norm_num : (1:ℝ)+1=2) ▸ similarity_directional_weight t _ _ z 1 ((H.hx _ hz _).of_le (by decide))
      ((H.he _ hz _).differentiableAt (by simp)) _ (c _)
    exact fix.mono fun w h=>by simpa only [one_mul] using h _
  have tfix (a) : along t.field (fun w=>tauValue E B w a) f.point= -(3*k)*tauValue E B f.point a := by
    exact (by norm_num : (2:ℝ)+1=3) ▸ similarity_directional_weight t _ _ _ 2 ((jet_smooth B _ (H.hx _ m) (H.he _ m) _).of_le (by decide))
      ((H.he _ m _).differentiableAt (by simp)) (qfix.mono fun w h=>h _) (near.self_of_nhds _)
  have reg:=(H.state_smooth m).differentiableAt (by simp)
  ext a
  rw [show fderiv ℝ (chartMeridianState f) f.point (t.field f.point) a =
    along t.field (fun z=>chartMeridianState f z a) f.point from
      DFunLike.congr_fun ((hasFDerivAt_pi'.mp reg.hasFDerivAt a).fderiv.symm) _]
  induction a using @Fin.addCases 15 2
  · rename_i j;induction j using @Fin.addCases 9 6
    · rename_i i;simpa [chartMeridianState,BasedFrame.state,state17,state15,Frame.weight,euler,E,B] using bfix.self_of_nhds i
    · rename_i i;simpa [chartMeridianState,BasedFrame.state,state17,state15,Frame.weight,euler,E,B,mul_assoc,mul_left_comm,mul_comm] using qfix.self_of_nhds i
  · rename_i i;simpa [chartMeridianState,BasedFrame.state,state17,Frame.weight,euler,E,B,mul_assoc,mul_left_comm,mul_comm] using tfix i

/-- A matched pair gives all seventeen original motion rows at any common rate,
using its actual material velocity in the ordered material frame. -/
theorem physical_similarity_motion_rows {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    {k : ℝ} (s t : Generator k) (v : V)
    (law : ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x))
    (vel : s.field f.chart.base.coords=∑ i,v i • materialColumns f f.point i) :
    motionColumns d f.state (Fin.snoc v k)=0 := by
  obtain ⟨_,m,_,_,sys⟩:=f.system pos inj
  let S:=KillingData.generator (0,s.field f.chart.base.coords)
  let T:=KillingData.generator (0,t.field f.point)
  have pair:=paired_mark_columns f 1 S T v
    (by simpa [S,T,KillingData.generator_field,KillingData.field] using law.self_of_nhds)
    (by simpa [S,KillingData.generator_field,KillingData.field,columns_at_mark] using vel)
  have eq : assemble (eigenFrame d f.axes) (fun _=>v) f.point=t.field f.point:=by
    simpa [T,assemble,KillingData.generator_field,KillingData.field,radiusRulers,chartReading] using pair.symm
  unfold BasedFrame.state
  rw [←variation_columns sys m (fun _=>v) k]
  change fderiv ℝ (chartMeridianState f) f.point (assemble _ _ f.point)+k • euler f.state=0
  rw [eq,physical_similarity_state_weights f s t pos inj law,neg_smul,neg_add_cancel]

/-- Conversely, each specified measured kernel vector gives a matched pair of the
specified rate with exactly those components in the material ruler. -/
theorem physical_motion_rows_iff {d : V} (f : BasedFrame d) (pos : ∀ i,0<d i) (inj : Function.Injective d)
    (v : V) (k : ℝ) :
    motionColumns d f.state (Fin.snoc v k)=0 ↔ ∃ s t : Generator k,
      s.field f.chart.base.coords=∑ i,v i • materialColumns f f.point i ∧
      ∀ᶠ x in 𝓝 f.chart.base.coords,fderiv ℝ (placed f.chart) x (s.field x)=t.field (placed f.chart x) := by
  constructor
  · intro ker
    obtain ⟨s,t,vel,law⟩:=paired_similarity_of_measured_kernel f pos inj v k ker
    have back:= (alignment_inverse_match f.chart s t law).self_of_nhds
    have mark : inverseCoord f.chart f.point=f.chart.base.coords:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
    change fderiv ℝ (inverseCoord f.chart) f.point (t.field f.point)=s.field (inverseCoord f.chart f.point) at back
    rw [mark,vel,map_sum] at back
    exact ⟨s,t,back.symm.trans (by simp [materialColumns]),law⟩
  · rintro ⟨s,t,vel,law⟩;exact physical_similarity_motion_rows f pos inj s t v law vel

end
end Ericksen.Plane.Dilation
