import Ericksen.PhysicalPolarSlab

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

open MeasureTheory

/-- The segment integral of a Cartesian one-form from a fixed base point. On a convex
coordinate tube the segment stays in the same lift, for arbitrarily large longitude. -/
def polarSegmentPressure (F : V→V →L[ℝ] ℝ) (o x : V) : ℝ :=
  ∫ t in (0:ℝ)..1,F (o+t • (x-o)) (x-o)

/-- A locally exact C¹ Cartesian one-form on an open convex coordinate domain has a
single pressure there. One base point fixes its additive constant. The neighborhood
and derivative bound used under the integral may depend on the endpoint. -/
theorem convex_tube_pressure (U : Set V) (op : IsOpen U) (cv : Convex ℝ U)
    (F : V→V →L[ℝ] ℝ) (reg : ∀ y∈U,ContDiffAt ℝ 1 F y)
    (localP : ∀ y∈U,∃ p : V→ℝ,∀ᶠ z in 𝓝 y,HasFDerivAt p (F z) z)
    {o : V} (ho : o∈U) :
    polarSegmentPressure F o o=0 ∧ ∀ x∈U,HasFDerivAt (polarSegmentPressure F o) (F x) x := by
  refine ⟨by simp [polarSegmentPressure],?_⟩
  intro x hx
  obtain ⟨R,hR,inc⟩:=Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  let K:=closedBall x (R/2)
  have incl : ball x (R/2) ⊆ K:=ball_subset_closedBall
  have hxK : x∈K:=mem_closedBall_self (by linarith)
  let path:=fun (x : V) (t : ℝ)=>o+t • (x-o)
  have path_in {y : V} (hy : y∈K) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : path y t∈U:=by
    have yu:=inc (closedBall_subset_ball (by linarith : R/2<R) hy)
    have eq : path y t=(1-t) • o+t • y:=by simp [path,smul_sub,sub_smul];abel
    rw [eq];exact cv ho yu (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hyp (y : V) (hy : y∈U) : ContDiffAt ℝ 1 F y ∧ ∀ v w : V,fderiv ℝ F y v w=fderiv ℝ F y w v:=by
    obtain ⟨p,dp⟩:=localP y hy
    exact ⟨reg y hy,symmetric_of_pressure (reg y hy) dp⟩
  let G := fun x t => F (path x t) (x-o)
  let D := fun x t => F (path x t) + t • (fderiv ℝ F (path x t)) (x-o)
  have cpath : Continuous (fun z : V × ℝ => path z.1 z.2) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hGD (z : V × ℝ) (hz : z ∈ K ×ˢ Icc (0:ℝ) 1) :
      ContinuousAt (fun w : V × ℝ => G w.1 w.2) z ∧ ContinuousAt (fun w : V × ℝ => D w.1 w.2) z := by
    have hF := (hyp _ (path_in hz.1 hz.2)).1
    have hf : ContinuousAt (fun w : V × ℝ => F (path w.1 w.2)) z := hF.continuousAt.comp (f := fun w : V × ℝ => path w.1 w.2) (cpath.continuousAt (x := z))
    have hdf : ContinuousAt (fun w : V × ℝ => fderiv ℝ F (path w.1 w.2)) z := ((hF.fderiv_right (m := 0) (by simp)).continuousAt).comp (f := fun w : V × ℝ => path w.1 w.2) (cpath.continuousAt (x := z))
    have hx := (continuous_fst.sub (continuous_const (y := o))).continuousAt (x := z)
    have e1 : ContinuousAt (fun w : V × ℝ => F (path w.1 w.2) (w.1-o)) z :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp (hf.prodMk hx)
    have e2 : ContinuousAt (fun w : V × ℝ => fderiv ℝ F (path w.1 w.2) (w.1-o)) z :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp (hdf.prodMk hx)
    exact ⟨e1, hf.add (continuous_snd.continuousAt.smul e2)⟩
  have cd : ContinuousOn (fun w : V × ℝ => D w.1 w.2) (K ×ˢ Icc (0:ℝ) 1) :=
    fun z hz => (hGD z hz).2.continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall x (R/2)).prod isCompact_Icc).exists_bound_of_continuousOn cd
  have line {x : V} (hx : x ∈ K) :
      ContinuousOn (G x) (Icc (0:ℝ) 1) ∧ ContinuousOn (D x) (Icc (0:ℝ) 1) := by
    have embed : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
    exact ⟨fun t ht => ((hGD (x,t) ⟨hx,ht⟩).1.comp embed.continuousAt).continuousWithinAt,
      fun t ht => ((hGD (x,t) ⟨hx,ht⟩).2.comp embed.continuousAt).continuousWithinAt⟩
  have derivX {x : V} (hx : x ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      HasFDerivAt (fun x => G x t) (D x t) x := by
    obtain ⟨hf,sym⟩ := hyp _ (path_in hx ht)
    have dh := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const o
    have seg := (dh.const_smul t).const_add o
    have H := ((hf.differentiableAt le_rfl).hasFDerivAt.comp x seg).clm_apply dh
    convert H using 1
    ext w
    simp [D, path, ContinuousLinearMap.comp_apply, add_comm]
    exact Or.inl (congrArg₂ (·-·) (sym x w) (sym o w))
  have derivT {x : V} (hx : x ∈ K) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => t • F (path x t)) (D x t) t := by
    have hf := (hyp _ (path_in hx ht)).1.differentiableAt le_rfl
    have seg := ((hasDerivAt_id t).smul_const (x-o)).const_add o
    simpa [D, path, add_comm] using (hasDerivAt_id t).smul (hf.hasFDerivAt.comp_hasDerivAt t seg)
  let ε:=R/2
  have he : 0<ε:=half_pos hR
  have uI : uIcc (0:ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have uO : uIoc (0:ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have intD : IntervalIntegrable (D x) volume 0 1 := ((line hxK).2.mono (by rw [uI])).intervalIntegrable
  have intG : IntervalIntegrable (G x) volume 0 1 := ((line hxK).1.mono (by rw [uI])).intervalIntegrable
  have Hd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (F := G) (F' := D) (a := 0) (b := 1) (bound := fun _ => M) he
    (show ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (G z) (volume.restrict (uIoc 0 1)) from by
      filter_upwards [ball_mem_nhds x he] with z hz
      rw [uO]
      exact ((line (incl hz)).1.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    intG (by rw [uO]; exact ((line hxK).2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_of_all _ (fun t ht z hz => hM (z,t) ⟨incl hz, Ioc_subset_Icc_self (uO ▸ ht)⟩))
    intervalIntegrable_const
    (ae_of_all _ (fun t ht z hz => derivX (incl hz) (Ioc_subset_Icc_self (uO ▸ ht))))
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => derivT hxK (uI ▸ ht)) intD
  have answer : (∫ t in (0:ℝ)..1, D x t) = F x := by
    simpa [path] using v
  rwa [answer] at Hd

end
end Ericksen.Plane.Dilation
