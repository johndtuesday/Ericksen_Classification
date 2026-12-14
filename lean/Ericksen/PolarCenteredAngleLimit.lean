import Ericksen.PolarMovingTensorJets
namespace Ericksen.Plane.Dilation
noncomputable section
open Meridian
set_option maxHeartbeats 250000
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- The horizontal angle at signed height, evaluated at the translated
log-radius and on the original sheet of a pole-distance zoom. -/
def poleZoomAngle {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (j : Fin 3) (δ h : ℝ) (k : ℤ) (p : P) :=
  poleFixedAngle g h j (p+(![Real.log δ,(k:ℝ)*(2*Real.pi)]:P))

/-- On the entire log plane the measured zoom angle is a single smooth
spectral observable at every point where the trace is positive. -/
theorem pole_zoom_angle_as_tensor {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) (δ h : ℝ) (k : ℤ) :
    poleZoomAngle g j δ h k=fun y => poleDyadRatio (poleSpectralReading d j (y 1,poleZoomStrain g δ h k (sliceMap y))) := by
  funext y;rw [(pole_zoom_spectral_angle g pos inj j δ h k y).2]
  unfold poleZoomAngle;congr 1;ext a;fin_cases a <;> simp [add_comm]

/-- A classified spiral has constant cylindrical strain on the full
angular cover, in the physical ruler even if the posed axis is reversed. -/
theorem pole_centered_tensor_constant {ch : Chart} {u v : V} (C : AlignedCylinder ch u v)
    (L : V → (Fin 3 → V)) (an : AnalyticOnNhd ℝ L univ) (o : V) (base : placed ch ch.base.coords=0)
    (germ : L =ᶠ[𝓝 o] fun y => spatialB ch (tubeLogPosition y-tubeLogPosition o)) :
    ∃ M : Mat,∀ y,poleCylTensor (y 1) (L y)=M := by
  let g:=poleCenteredPose C.h o
  let A:=logShearBlock C.A C.M C.K C.E
  have axis : Set.range (fun s => g.act (cyl 0 0 s))={y : V | y 0=0 ∧ y 1=0} := by
    simpa only [g,poleCenteredPose,Motion.act,add_assoc] using recentered_spatial_centerline C L an o base germ
  refine ⟨BlockStress.conjugate (poleOrientation g) (A*A.transpose),fun y => ?_⟩
  have eq : L y=BlockStress.conjugate (F3.rotation (y 1)) (BlockStress.conjugate (poleOrientation g) (A*A.transpose)) := by
    rw [recentered_spiral_tensor C L an o base germ];change poleCoverTensor g _ y=_
    simp [poleCoverTensor,pole_physical_frame g axis,BlockStress.conjugate,transpose_mul,Matrix.mul_assoc,A]
  rw [eq,pole_cyl_tensor_cancel]

/-- A translated sequence of physical angles converges to zero in
first derivative at a moving witness whenever its limiting cylindrical
spectral reading is locally constant and the trace stays positive. -/
theorem pole_zoom_angle_gradient_limit {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3)
    (δ h : ℕ → ℝ) (k : ℕ → ℤ) (x : ℕ → P) (o : P) (cv : Tendsto x atTop (𝓝 o))
    (L : V → (Fin 3 → V)) (lim : ContDiffAt ℝ 2 L (sliceMap o))
    (sm : ∀ n,DifferentiableAt ℝ (poleZoomStrain g (δ n) (h n) (k n)) (sliceMap (x n)))
    (jets : ∀ K : Set V,IsCompact K → ∀ w,TendstoUniformlyOn (fun n => poleTensorWord w (poleZoomStrain g (δ n) (h n) (k n))) (poleTensorWord w L) atTop K)
    (floor : ∀ᶠ n in atTop,3/4≤poleLineTrace (poleSpectralReading d j (x n 1,poleZoomStrain g (δ n) (h n) (k n) (sliceMap (x n)))))
    (stationary : fderiv ℝ (fun y : P => poleDyadRatio (poleSpectralReading d j (y 1,L (sliceMap y)))) o=0) :
    Tendsto (fun n => fderiv ℝ (poleZoomAngle g j (δ n) (h n) (k n)) (x n)) atTop (𝓝 0) := by
  let T (n : ℕ) := poleZoomStrain g (δ n) (h n) (k n)
  let G (q : ℝ × (Fin 3 → V)) := poleDyadRatio (poleSpectralReading d j q)
  have v := (pole_moving_tensor_jet (T:=T) (x:=fun n => sliceMap (x n)) (o:=sliceMap o) lim (sliceMap.continuous.continuousAt.tendsto.comp cv) jets).1
  have joint := ((continuous_apply (1:Fin 2)).continuousAt.tendsto.comp cv).prodMk_nhds v
  obtain ⟨ct,rg⟩:=pole_spectral_ratio_regular d j (o 1,L (sliceMap o))
  have lo : 3/4≤poleLineTrace (poleSpectralReading d j (o 1,L (sliceMap o))) :=
    ge_of_tendsto (ct.continuous.continuousAt.tendsto.comp joint) floor
  have ne : poleLineTrace (poleSpectralReading d j (o 1,L (sliceMap o)))≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) lo)
  have result:=pole_moving_angle_derivative (T:=T) (L:=L) (G:=G) cv sm lim jets (rg ne)
  change Tendsto _ atTop (𝓝 (fderiv ℝ (fun y : P => poleDyadRatio (poleSpectralReading d j (y 1,L (sliceMap y)))) o)) at result
  have result0 := (congrArg (fun v : P →L[ℝ] ℂ => Tendsto (fun n => fderiv ℝ (fun y : P => G (y 1,T n (sliceMap y))) (x n)) atTop (𝓝 v)) stationary).mp result
  exact result0.congr (fun n => congrArg (fun F : P → ℂ => fderiv ℝ F (x n)) (pole_zoom_angle_as_tensor g pos inj j (δ n) (h n) (k n)).symm)

/-- A stationary tangent angle on the reference plane, convergence of its
strain jets, and the finite shell projection floor imply decay at the original
moving shell marks on their recorded sheets. -/
theorem pole_shell_gradient_of_stationary_limit {d c q U w S e s τ B i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (iso : PoleIsolatedLabel g e i s τ B) (j : Fin 3) (hj : j≠i)
    {f : V → BasedFrame (fun j => (d j)⁻¹)}
    (rep : ∀ x,(f x).chart=reciprocalChart (g.frame x).chart ∧ (f x).point=tubeLogPosition x)
    (z : ℕ → poleSide e) (small : Tendsto (fun n => poleSideRadius (z n)) atTop (𝓝 0))
    (σ : ℕ → ℕ) (mono : StrictMono σ) (t : ℕ → ℝ) (k : ℕ → ℤ) (a : ℝ) (ct : Tendsto t atTop (𝓝 a))
    (wind : ∀ n,t n+(k n:ℝ)*(2*Real.pi)=(z (σ n)).val.val.2)
    (L : V → (Fin 3 → V)) (an : AnalyticOnNhd ℝ L univ)
    (jets : ∀ K : Set V,IsCompact K → ∀ w',TendstoUniformlyOn (fun n => poleTensorWord w'
      (poleZoomStrain g (poleSideRadius (z (σ n))) (Real.cos (z (σ n)).val.val.1) (k n))) (poleTensorWord w' L) atTop K)
    (stationary : fderiv ℝ (fun y : P => poleDyadRatio (poleSpectralReading d j (y 1,L (sliceMap y)))) ![0,a]=0) :
    Tendsto (fun n => let a:=(z (σ n)).val.val
      fderiv ℝ (poleFixedAngle g (Real.cos a.1) j) ![Real.log (Real.sin a.1),a.2]) atTop (𝓝 0) := by
  let δ (n : ℕ) := poleSideRadius (z (σ n))
  let h (n : ℕ) := Real.cos (z (σ n)).val.val.1
  let x (n : ℕ) : P := ![0,t n]
  let o : P := ![0,a]
  have cv : Tendsto x atTop (𝓝 o) := tendsto_pi_nhds.mpr fun i => by fin_cases i <;> first | exact ct | exact tendsto_const_nhds
  have pd (n) : 0<δ n := Real.sin_pos_of_pos_of_lt_pi (z (σ n)).val.property.1.1 (z (σ n)).val.property.1.2
  obtain ⟨b,pb,_,bd⟩:=pole_horizontal_length_floor pos inj g H iso
  have width := (small.comp mono.tendsto_atTop).eventually (Iio_mem_nhds pb)
  have floor : ∀ᶠ n in atTop,3/4≤poleLineTrace (poleSpectralReading d j (x n 1,poleZoomStrain g (δ n) (h n) (k n) (sliceMap (x n)))) := by
    filter_upwards [width] with n hn
    rw [(pole_zoom_spectral_angle g pos inj j (δ n) (h n) (k n) (x n)).1]
    change 3/4≤horizontalLengthSq (poleDirector (g.frame (poleZoomLabel (δ n) (h n) (k n) ![0,t n,0])) j (g.frame (poleZoomLabel (δ n) (h n) (k n) ![0,t n,0])).chart.base.coords)
    have mk : poleZoomLabel (δ n) (h n) (k n) ![0,t n,0]=poleUnitLabel (z (σ n)).val := pole_zoom_unit_label _ _ _ (wind n)
    rw [mk];exact bd _ hn.le j hj
  have res := pole_zoom_angle_gradient_limit g pos inj j δ h k x o cv L ((an _ trivial).contDiffAt)
    (fun n => ((pole_zoom_strain_analytic pos inj g f rep _ _ (pd n) _ _ trivial).differentiableAt))
    jets floor stationary
  apply res.congr;intro n
  change fderiv ℝ (fun y => poleFixedAngle g (h n) j (y+(![Real.log (δ n),(k n:ℝ)*(2*Real.pi)]:P))) (x n) = _
  rw [fderiv_comp_add_right]
  congr 1;ext b;fin_cases b
  · simp [x,δ,poleSideRadius]
  · exact wind n


/-- For a sequence approaching a genuine end on its chosen side, the full
spiral tangent gives a subsequence with vanishing physical angle derivative
at the original shell marks, even with unbounded integer winding. -/
theorem pole_spiral_shell_angle_subsequence {d c q U w S e s τ B i} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (H : PoleMatchedDevelopment g)
    (iso : PoleIsolatedLabel g e i s τ B) (j : Fin 3) (hj : j≠i)
    {f : V → BasedFrame (fun j => (d j)⁻¹)}
    (rep : ∀ x,(f x).chart=reciprocalChart (g.frame x).chart ∧ (f x).point=tubeLogPosition x)
    (z : ℕ → poleSide e) (small : Tendsto (fun n => poleSideRadius (z n)) atTop (𝓝 0))
    (tangent : UnitPoleSpiral g f (fun n => (z n).val)) :
    ∃ σ : ℕ → ℕ,StrictMono σ ∧ Tendsto (fun n =>
      let a:=(z (σ n)).val.val
      fderiv ℝ (poleFixedAngle g (Real.cos a.1) j) ![Real.log (Real.sin a.1),a.2]) atTop (𝓝 0) := by
  obtain ⟨σ,t,k,a,L,r,T,u,v,F,C,mono,_,ct,wind,_,an,_,_,_,_,jets,germ,_,_,_⟩:=tangent
  obtain ⟨M,center⟩ := pole_centered_tensor_constant C L an ![0,a,0] F.marked germ
  have stable : (fun y : P => poleDyadRatio (poleSpectralReading d j (y 1,L (sliceMap y)))) =
      fun _ => poleDyadRatio (principalProjector d M.adjugate j) := by
    funext y;unfold poleSpectralReading;rw [show poleCylTensor (y 1) (L (sliceMap y)) = M from center (sliceMap y)]
  exact ⟨σ,mono,pole_shell_gradient_of_stationary_limit g pos inj H iso j hj rep z small σ mono t k a ct wind L an jets
    (by rw [stable];simp)⟩

end
end Ericksen.Plane.Dilation
