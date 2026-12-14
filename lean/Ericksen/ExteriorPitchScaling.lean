import Ericksen.AngularSpeedRange
import Ericksen.MatchedRotationClosure

namespace Ericksen.Plane.ScrewExterior
noncomputable section
open Set Metric Filter Topology Local Phase Frame Cartesian Compatibility Matrix

/-- For an arbitrary screw and arbitrary Cartesian marks, the axial
contraction after simultaneous radius normalization is the original
contraction divided by the radius. -/
theorem normalized_pitch (s : Generator 0) (x : V) (r : ℝ) :
    dot s.spin (radiusGenerator s x r).translation=r⁻¹*dot s.spin s.translation := by
  change dotProduct s.spin (r⁻¹ • s.field x)=_
  simp only [Generator.field,zero_smul,zero_add,dotProduct_smul,dotProduct_add,s.rotation_eq_cross,
    dot_self_cross,zero_add]; rfl

/-- Any finite translation limit of a fixed screw recentered at arbitrary
marks and rescaled at radii tending to infinity has zero axial component. -/
theorem normalized_pitch_limit (s : Generator 0) (x : ℕ → V) {r : ℕ → ℝ} (far : Tendsto r atTop atTop)
    {v : V} (cv : Tendsto (fun n=>(radiusGenerator s (x n) (r n)).translation) atTop (𝓝 v)) :
    dot s.spin v=0 := by
  have ct : Continuous (fun z:V=>dot s.spin z):=by unfold dot; fun_prop
  have pitch:=(tendsto_inv_atTop_zero.comp far).mul_const (dot s.spin s.translation)
  exact tendsto_nhds_unique (ct.continuousAt.tendsto.comp cv)
    (by simpa only [Function.comp_def,normalized_pitch,zero_mul] using pitch)

/-- Compactness of both normalized Cartesian velocities on a sequence at
source radius r. Only the fixed spectrum, matching and the Euclidean
squared-speed profile are required. The material speed in the limit is
exactly the magnitude of the original angular velocity. -/
theorem normalized_velocity_subsequence {d : V} (pos : ∀ i,0<d i)
    (s t : Generator 0) (g : ℕ → BasedFrame d) (push : ∀ n,forwardMatch (g n) s t)
    {r : ℕ → ℝ} (pr : ∀ n,0<r n) (far : Tendsto r atTop atTop)
    (profile : ∀ n,speedSq s (g n).chart.base.coords=pitchSquare s+dot s.spin s.spin*(r n)^2) :
    ∃ (φ : ℕ → ℕ) (u v : V),StrictMono φ ∧
      Tendsto (fun n=>(radiusGenerator s (g (φ n)).chart.base.coords (r (φ n))).translation) atTop (𝓝 u) ∧
      Tendsto (fun n=>(radiusGenerator t (g (φ n)).point (r (φ n))).translation) atTop (𝓝 v) ∧
      dot u u=dot s.spin s.spin := by
  let A:=fun n=>(radiusGenerator s (g n).chart.base.coords (r n)).translation
  let B:=fun n=>(radiusGenerator t (g n).point (r n)).translation
  let h:=‖d‖
  have spectral (i) : d i∈Icc 0 h:=⟨(pos i).le,(le_abs_self _).trans (norm_le_pi_norm d i)⟩
  have scale (G : Generator 0) (p : V) (δ : ℝ) :
      dot (radiusGenerator G p δ).translation (radiusGenerator G p δ).translation=δ⁻¹^2*speedSq G p := by
    change dotProduct (δ⁻¹ • G.field p) (δ⁻¹ • G.field p)=δ⁻¹^2*dotProduct (G.field p) (G.field p)
    rw [smul_dotProduct,dotProduct_smul]; simp only [smul_eq_mul]; ring
  have aeq (n) : dot (A n) (A n)= (r n)⁻¹^2*pitchSquare s+dot s.spin s.spin:=by
    rw [show dot (A n) (A n)=_ from scale s _ _,profile]; field_simp [(pr n).ne']
  have acv : Tendsto (fun n=>dot (A n) (A n)) atTop (𝓝 (dot s.spin s.spin)):=by
    simpa only [aeq,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add] using
      (((tendsto_inv_atTop_zero.comp far).pow 2).mul_const (pitchSquare s)).add_const (dot s.spin s.spin)
  have ble (n) : dot (B n) (B n)≤h*dot (A n) (A n):=by
    change dot (radiusGenerator _ _ _).translation _≤h*dot (radiusGenerator _ _ _).translation _
    rw [scale,scale,mul_left_comm]; exact mul_le_mul_of_nonneg_left (matched_square_bounds pos spectral _ _ _ (push n)).2 (sq_nonneg _)
  let c:=dot s.spin s.spin+1
  have bounded (v:V) {m:ℝ} (hv : dot v v≤m) : ‖v‖≤max 1 m:=by
    apply (pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left ..))).mpr
    intro i
    have hi : v i*v i≤dot v v:=Finset.single_le_sum (f:=fun j=>v j*v j) (fun j _=>mul_self_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [le_max_left (1:ℝ) m,le_max_right (1:ℝ) m]
  let K:=closedBall (0:V) (max 1 c) ×ˢ closedBall (0:V) (max 1 (h*c))
  have ev : ∀ᶠ n in atTop,(A n,B n)∈K:=by
    filter_upwards [acv.eventually (gt_mem_nhds (show dot s.spin s.spin<c by dsimp [c]; linarith))] with n hn
    exact ⟨mem_closedBall_zero_iff.mpr (bounded _ hn.le),
      mem_closedBall_zero_iff.mpr (bounded _ ((ble n).trans (mul_le_mul_of_nonneg_left hn.le (norm_nonneg d))))⟩
  have ck : IsCompact K:=(isCompact_closedBall ..).prod (isCompact_closedBall ..)
  obtain ⟨z,_,φ,mono,lim⟩:=ck.tendsto_subseq' ev.frequently
  have ucv : Tendsto (A ∘ φ) atTop (𝓝 z.1):=continuous_fst.continuousAt.tendsto.comp lim
  have vcv : Tendsto (B ∘ φ) atTop (𝓝 z.2):=continuous_snd.continuousAt.tendsto.comp lim
  have ct : Continuous (fun z:V=>dot z z):=by unfold dot; fun_prop
  exact ⟨φ,z.1,z.2,mono,ucv,vcv,tendsto_nhds_unique (ct.continuousAt.tendsto.comp ucv) (acv.comp mono.tendsto_atTop)⟩

end
end Ericksen.Plane.ScrewExterior
