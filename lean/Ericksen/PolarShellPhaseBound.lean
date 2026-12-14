import Ericksen.PolarDevelopedObstruction

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Exact candidate scaling law for the horizontal Cartesian phase length
under the homothety back to the unit section. -/
def PoleShellAmplitudeLaw {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S) : Prop :=
  ∀ y : V,polePlaneAmplitude (poleDevelopedCartesian g y)*Real.exp (tubeLogPolar y 1)=
    polePlaneAmplitude (poleDevelopedCartesian g (poleUnitLabel (tubeShellLabel ω y)))

/-- The shell projection of an interior zoom label is on the same polar side
and has cylindrical radius at most twice the recording radius, including all
windings. The lower height bound is three quarters in the unit ruler. -/
theorem pole_zoom_shell_radius {δ h s : ℝ} (pd : 0<δ) (hs : δ≤s) (height : 3/4≤|h|)
    (k : ℤ) (x : P) (disk : Real.exp (x 0)<3/2) (ω : ℝ) :
    let y:=poleZoomLabel δ h k (sliceMap x)
    let z:=tubeShellLabel ω y
    3/4≤Real.exp (tubeLogPolar y 1) ∧ 0<h*Real.cos z.val.1 ∧ Real.sin z.val.1≤2*s := by
  intro y z
  obtain ⟨_,_,rad,ax⟩:=tube_log_polar_data.2 y
  let r:=Real.exp (tubeLogPolar y 1)
  have pr : 0<r:=Real.exp_pos _
  have restored : y 2=h:=by simp [y,poleZoomLabel,sliceMap]
  have horizontal : Real.exp (y 0)=δ*Real.exp (x 0):=by simp [y,poleZoomLabel,sliceMap,Real.exp_add,Real.exp_log pd]
  change r*Real.cos z.val.1=y 2 at ax
  change r*Real.sin z.val.1=Real.exp (y 0) at rad
  rw [restored] at ax;rw [horizontal] at rad
  have lower : |h|≤r:=by rw [←ax,abs_mul,abs_of_pos pr];exact mul_le_of_le_one_right pr.le (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have floor:=height.trans lower
  refine ⟨floor,?_,?_⟩
  · have hn : h≠0:=abs_pos.mp (by linarith)
    have cs : Real.cos z.val.1=h/r:=(eq_div_iff pr.ne').mpr (by linarith)
    rw [cs,←mul_div_assoc];exact div_pos (mul_self_pos.mpr hn) pr
  · have upper : r*(2*s)≥(3/4)*(2*s):=mul_le_mul_of_nonneg_right floor (by linarith)
    have rd:=mul_le_mul_of_nonneg_left disk.le pd.le
    apply le_of_mul_le_mul_left (a:=r) _ pr
    nlinarith only [rad,upper,rd,hs]

/-- If horizontal phase length obeys the shell transport law, a fourfold
dyadic shell bound gives an eightfold Cartesian bound throughout the whole
enlarged lifted disk, with one tail for all log radii and all longitudes. -/
theorem pole_dyadic_disk_amplitude {d c q U ω S} (g : DevelopedPolarFamily d c q U ω S)
    (law : PoleShellAmplitudeLaw g) (δ h s A : ℕ→ℝ) (k : ℕ→ℤ) (pd : ∀ n,0<δ n)
    (ds : ∀ n,δ n≤s n) (height : Tendsto (fun n=>|h n|) atTop (𝓝 1))
    (shell : ∀ n,∀ z : shellStrip,0<h n*Real.cos z.val.1 → Real.sin z.val.1≤2*s n →
      polePlaneAmplitude (poleDevelopedCartesian g (poleUnitLabel z))≤4*A n) :
    ∀ᶠ n in atTop,∀ x∈poleLogDisk (Real.log (3/2)),polePlaneAmplitude
      (poleDevelopedCartesian g (poleZoomLabel (δ n) (h n) (k n) (sliceMap x)))≤8*A n := by
  filter_upwards [height.eventually (Ioi_mem_nhds (by norm_num : (3/4:ℝ)<1))] with n hn x hx
  let y:=poleZoomLabel (δ n) (h n) (k n) (sliceMap x)
  have disk : Real.exp (x 0)<3/2:=(Real.lt_log_iff_exp_lt (by norm_num)).mp hx
  obtain ⟨floor,side,reach⟩:=pole_zoom_shell_radius (pd n) (ds n) (le_of_lt hn) (k n) x disk ω
  have bd:=(law y).le.trans (shell n (tubeShellLabel ω y) side reach)
  have lo : 1/2≤Real.exp (tubeLogPolar y 1):=by linarith
  have product:=mul_le_mul_of_nonneg_left lo (Real.sqrt_nonneg _ : 0≤polePlaneAmplitude (poleDevelopedCartesian g y))
  change polePlaneAmplitude (poleDevelopedCartesian g y)≤8*A n
  change polePlaneAmplitude (poleDevelopedCartesian g y)*(1/2)≤polePlaneAmplitude (poleDevelopedCartesian g y)*Real.exp (tubeLogPolar y 1) at product
  linarith

end
end Ericksen.Plane.Dilation
