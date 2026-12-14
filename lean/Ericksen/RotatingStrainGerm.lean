import Ericksen.OrbitRadialReadings

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes KillingFlow

/-- Orthogonal conjugation of an isochoric symmetric strain preserves
its three fixed spectral invariants, in either orientation. -/
theorem orbit_spectral_readings (T E : Mat) (L K : ℝ) (ort : E.transpose*E=1) (sym : T.transpose=T)
    (dt : T.det=1) (tr : T.trace=L) (ad : T.adjugate.trace=K) :
    let G:=BlockStress.conjugate E T
    G.transpose=G ∧ G.trace=L ∧ G.adjugate.trace=K ∧ G.det=1 := by
  have e:=orthogonal_gram_data sym dt ort
  exact ⟨e.1,(OrbitPair.trace_orthogonal E T ort).trans tr,by
    rw [BlockStress.adjugate_conj E T ort];exact (OrbitPair.trace_orthogonal E _ ort).trans ad,e.2⟩

/-- The complete Gram matrix, including its signed shear, is locally fixed
along the actual rotation in a rigidly transported frame at every noncritical
point satisfying the two scalar first integrals and transverse alignment. -/
theorem level_rotation_strain_germ (g : Generator 0) (T : V → Mat) (p x : V) (L K : ℝ)
    (center : g.field p=0) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ᶠ y in 𝓝 x,∀ i j,ContDiffAt ℝ 2 (fun z=>T z i j) y)
    (iso : ∀ᶠ y in 𝓝 x,(T y).transpose=T y ∧ (T y).det=1 ∧ (T y).trace=L ∧ (T y).adjugate.trace=K)
    (level : ∀ᶠ y in 𝓝 x,(∃ c : ℝ,c≠0 ∧ g.field y=c • sphereField T p 1 y) ∧
      along g.field (coneReading T p) y=0 ∧ along g.field (coneSpeed T p) y=0) :
    let G:=orbitGramReading g T (coneFrame T p x) x
    G =ᶠ[𝓝 0] fun _=>G 0 := by
  intro G
  let B:=coneFrame T p x;let r:=coneRadius p x
  obtain ⟨unit,rad,_⟩:=cone_frame_orthogonal T p x hr hv
  have ct : ContinuousAt T x:=continuousAt_pi.mpr fun i=>continuousAt_pi.mpr fun j=>(reg.self_of_nhds i j).continuousAt
  have R:=cone_frame_regular T p x hr hv reg.self_of_nhds
  have near:=((cone_radial_regular p x hr).1.continuousAt.tendsto.eventually (eventually_gt_nhds hr)).and
    (R.2.2.1.continuousAt.tendsto.eventually (eventually_gt_nhds hv))
  have smooth:= (near.and reg).mono fun y ⟨⟨r,v⟩,s⟩=>cone_frame_regular T p y r v s
  have u:=orbit_scalar_integral g (coneReading T p) x ((smooth.and level).mono fun _ ⟨s,h⟩=>⟨s.1.differentiableAt (by decide),h.2.1⟩)
  have v:=orbit_scalar_integral g (coneSpeed T p) x ((smooth.and level).mono fun _ ⟨s,h⟩=>⟨s.2.2.1.differentiableAt (by decide),h.2.2⟩)
  have tend : Tendsto (fun t=>act g t x) (𝓝 0) (𝓝 x):=by simpa only [act_zero] using (act_time g 0 x).continuousAt.tendsto
  obtain ⟨k,nk,vel⟩:=level.self_of_nhds.1
  have speed : g.field x=(k*r) • B 2:=by simpa only [sphereField,smul_smul] using vel
  have H : ∀ᶠ t in 𝓝 (0:ℝ),(G t).transpose=G t ∧ G t 2 0=0 ∧ G t 0 0=coneReading T p x ∧
      (2*G t 1 0)^2=(coneSpeed T p x)^2 ∧ (G t).trace=L ∧ (G t).adjugate.trace=K ∧ (G t).det=1 := by
    filter_upwards [tend.eventually near,tend.eventually iso,tend.eventually level,u,v] with t N I S U Vv
    have o:=(orbit_ruler_matrix g B unit t).2
    have ray:=orbit_radial_ruler g p x r (k*r) B center rad speed t
    have tang:=orbit_gradient_transverse T p _ g _ (mul_ne_zero nk hr.ne') ray.2 N.1 N.2 S.1
    have a:=radial_observation_entries T p _ hr _ o ray.1 tang
    have b:=orbit_spectral_readings _ _ L K o I.1 I.2.1 I.2.2.1 I.2.2.2
    exact ⟨b.1,a.2.1,a.1.trans U,a.2.2.trans (congrArg (·^2) Vv),b.2⟩
  obtain ⟨_,_,u0,v0,tr,ad,dt⟩:=H.self_of_nhds
  apply orbit_strain_germ G 0 (orbit_gram_continuous g T B x ct)
  · intro z;rw [z] at v0;nlinarith [sq_pos_of_pos hv]
  filter_upwards [H] with t h
  exact ⟨h.1,h.2.1,h.2.2.1.trans u0.symm,by linarith only [show (2*G t 1 0)^2=(2*G 0 1 0)^2 from h.2.2.2.1.trans v0.symm],
    h.2.2.2.2.1.trans tr.symm,h.2.2.2.2.2.1.trans ad.symm,h.2.2.2.2.2.2.trans dt.symm⟩

end
end Ericksen.Plane.Dilation
