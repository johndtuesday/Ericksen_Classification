import Ericksen.ProperZoomVelocities

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Metric Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes ScrewExterior

/-- Matching and the actual marked singular values control the two speeds
in both directions by a single constant for the fixed spectrum. -/
theorem proper_matched_speed_bounds (d : V) (pos : ∀ i,0<d i) :
    ∃ k : ℝ,0<k ∧ ∀ (f : BasedFrame d) (Y D : Generator 1),
    fderiv ℝ (placed f.chart) f.chart.base.coords (Y.field f.chart.base.coords)=D.field f.point →
    ‖D.field f.point‖≤k*‖Y.field f.chart.base.coords‖ ∧ ‖Y.field f.chart.base.coords‖≤k*‖D.field f.point‖ := by
  obtain ⟨k,pk,h⟩:=spectral_speed_bounds d pos
  refine ⟨k,pk,?_⟩;intro f Y D pm
  let x:=inverseCoord f.chart f.point
  have base : x=f.chart.base.coords:=congrArg Material.coords (f.chart.leftInv _ f.chart.hasBase)
  let A:=gradient f.chart.place x
  have v : A.mulVec (Y.field x)=D.field f.point:=by change (jac (placed f.chart) x).mulVec _=_;rw [mat_action,base];exact pm
  have sp:=f.frame.self_of_nhds
  have b:=h A (f.axes f.point) sp.2.1 sp.2.2.1 (Y.field x)
  rwa [v,base] at b

/-- The two centered radii of physically matched unit-rate similarities
are uniformly comparable over all marks at the fixed positive spectrum.
The constants are independent of both centers and their translations. -/
theorem proper_matched_radius_bounds (d : V) (pos : ∀ i,0<d i) (Y D : Generator 1) :
    ∃ K : ℝ,0<K ∧ ∀ (f : BasedFrame d) (q p : V),Y.field q=0 → D.field p=0 →
      fderiv ℝ (placed f.chart) f.chart.base.coords (Y.field f.chart.base.coords)=D.field f.point →
      ‖f.point-p‖≤K*‖f.chart.base.coords-q‖ ∧ ‖f.chart.base.coords-q‖≤K*‖f.point-p‖ := by
  obtain ⟨k,pk,speed⟩:=proper_matched_speed_bounds d pos
  obtain ⟨l,pl,yl⟩:=proper_increment_comparison Y;obtain ⟨h,ph,dh⟩:=proper_increment_comparison D
  refine ⟨h*k*l,by positivity,?_⟩;intro f q p yq dp pm
  obtain ⟨v,u⟩:=speed f Y D pm
  rw [proper_center_increment Y q _ yq,proper_center_increment D p _ dp] at v u
  have a:=yl (f.chart.base.coords-q);have b:=dh (f.point-p)
  constructor
  · calc
      _≤h*(k*(l*‖f.chart.base.coords-q‖)):= b.2.trans (mul_le_mul_of_nonneg_left (v.trans (mul_le_mul_of_nonneg_left a.1 pk.le)) ph.le)
      _=_:=by ring
  · calc
      _≤l*(k*(h*‖f.point-p‖)):= a.2.trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left b.1 pk.le)) pl.le)
      _=_:=by ring

/-- From a compact band of centered material displacements away from the
spin axis, extract simultaneous velocity limits. Both survive the zoom;
the material rotation of its limiting velocity also survives. No target
pole exclusion or assumed velocity limits enter. -/
theorem proper_band_velocity_limits {d : V} (pos : ∀ i,0<d i) (g : ℕ → BasedFrame d)
    (Y D : Generator 1) (q : V) (cen : Y.field q=0) (B : Set V) (cp : IsCompact B)
    (off : ∀ v∈B,Y.rotation v≠0) (band : ∀ n,(g n).chart.base.coords-q∈B)
    (pm : ∀ n,fderiv ℝ (placed (g n).chart) (g n).chart.base.coords (Y.field (g n).chart.base.coords)=D.field (g n).point) :
    ∃ φ : ℕ → ℕ,StrictMono φ ∧ ∃ u v : V,u≠0 ∧ v≠0 ∧ Y.rotation u≠0 ∧
      Tendsto (fun n=>Y.field (g (φ n)).chart.base.coords) atTop (𝓝 u) ∧
      Tendsto (fun n=>D.field (g (φ n)).point) atTop (𝓝 v) := by
  obtain ⟨k,pk,speed⟩:=proper_matched_speed_bounds d pos
  obtain ⟨M,upper⟩:=cp.exists_bound_of_continuousOn (properIncrement Y).continuous.continuousOn
  let x:=fun n=>(g n).chart.base.coords-q
  let v:=fun n=>D.field (g n).point
  have val (n) : Y.field (g n).chart.base.coords=properIncrement Y (x n):=proper_center_increment Y q _ cen
  have mem (n) : (x n,v n)∈B ×ˢ closedBall (0:V) (k*M):=by
    refine ⟨band n,?_⟩;rw [mem_closedBall,dist_zero_right]
    exact (speed _ Y D (pm n)).1.trans (mul_le_mul_of_nonneg_left (by rw [val n]; exact upper _ (band n)) pk.le)
  obtain ⟨⟨z,b⟩,hb,φ,mono,lim⟩:=(cp.prod (isCompact_closedBall (0:V) (k*M))).tendsto_subseq mem
  have cz : Tendsto (fun n=>x (φ n)) atTop (𝓝 z):=continuous_fst.continuousAt.tendsto.comp lim
  have cv : Tendsto (fun n=>v (φ n)) atTop (𝓝 b):=continuous_snd.continuousAt.tendsto.comp lim
  let a:=properIncrement Y z
  have ca : Tendsto (fun n=>Y.field (g (φ n)).chart.base.coords) atTop (𝓝 a):=by
    simp only [val];exact (properIncrement Y).continuous.continuousAt.tendsto.comp cz
  have spin : Y.rotation a≠0:=fun h=>off z hb.1 ((proper_increment_accel Y z).mp h)
  have na : a≠0:=by intro h;exact spin (by rw [h,map_zero])
  have lower : ‖a‖≤k*‖b‖:=le_of_tendsto_of_tendsto ca.norm (cv.norm.const_mul k) (Eventually.of_forall fun n=>(speed _ Y D (pm (φ n))).2)
  have nb : b≠0:=by intro h;rw [h,norm_zero,mul_zero] at lower;exact (not_lt_of_ge lower) (norm_pos_iff.mpr na)
  exact ⟨φ,mono,a,b,na,nb,spin,ca,cv⟩

end
end Ericksen.Plane.Dilation
