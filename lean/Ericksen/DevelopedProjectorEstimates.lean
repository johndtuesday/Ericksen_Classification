import Ericksen.PolarProjectorRuler

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Metric Local Cartesian Phase Frame Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- In the very chart family that supplies the global pressure, the two horizontal
projector components and oriented axial shear satisfy the two distinct powers of
physical radius. One bound and one tube width work for every real angular label. -/
theorem developed_projector_estimates {d : V} (pos : ∀ j,0<d j) (inj : Function.Injective d)
    (c : MaterialCircleBand) (q : V) (sc : c.sourceCenter=0) (cd : c.spatial.field q=0)
    (U : Mat) (ort : U.transpose*U=1) (det : U.det=1)
    (ω e : ℝ) (pw : 0<ω) (spin : c.material.spin=ω • U.mulVec (basisVector 2)) (pole : e=0 ∨ e=Real.pi)
    (S : C(shellStrip,AmbientGerm (id : V→V))) (G : shellStrip→V) (N : ℕ) (i : Fin 3) (K η : ℝ) (nN : 1≤N) (pη : 0<η)
    (phys : ∀ z,(S z).base=materialShellMark c.sourceCenter U 1 z ∧ materialRealizedGerm d c (S z))
    (rates : polarSpectralRates d c U 1 e S G N i K η)
    (g : DevelopedPolarFamily d c q U ω S) (l h : ℝ) (pl : 0<l) :
    ∃ M>0,∃ ε>0,∀ (b r z t : ℝ),0<b*r → b*r<ε → z∈Icc l h →
      let R:=polarPrismRows g i b (Real.cos e) (t,r,z)
      |R 1|≤M*(b*r)^(2*(N:ℝ)⁻¹) ∧ |R 0|≤M*(b*r)^(2*(N:ℝ)⁻¹) ∧ |R 2|≤M*(b*r)^((N:ℝ)⁻¹) := by
  let T:=max |Real.log l| |Real.log (h+1)|
  have pt : 0≤T:=(abs_nonneg _).trans (le_max_left ..)
  obtain ⟨M,pM,δ,pδ,bounds⟩:=transported_polar_tube_projector d pos inj c q sc cd U ort det ω e pw spin pole S G N i K η T nN pη pt phys rates
  let C:=Real.pi/(2*l)
  have pC : 0<C:=by dsimp [C];positivity
  refine ⟨M,pM,min 1 (δ/C),lt_min zero_lt_one (div_pos pδ pC),?_⟩
  intro b r z t p thin ax
  let x:=polarPrismLabel b (Real.cos e) (t,r,z)
  let s:=tubeShellLabel ω x
  let τ:=tubeLogPolar x 1
  obtain ⟨tim,ang,rad⟩:=developed_slab_coordinates pl pole b r z t ω p (thin.le.trans (min_le_left ..)) ax
  have close : |s.val.1-e|<δ:=ang.trans_lt (by rw [mul_comm];exact (lt_div_iff₀ pC).mp (thin.trans_le (min_le_right ..)))
  obtain ⟨f,mk,gr,actual⟩:=g.shell x
  obtain ⟨f',mark,agree,bnd⟩:=bounds s f τ tim mk gr close
  have position : properRay c.material 0 f.chart.base.coords τ=U.mulVec (tubeLogPosition x):=by
    rw [mk];exact (tube_shell_parametrization c sc U ort det ω spin).2 x
  rw [position] at mark agree
  change placed f'.chart =ᶠ[𝓝 (U.mulVec (tubeLogPosition x))] polarTransport c.material c.spatial q τ (placed f.chart) at agree
  have eq : placed (g.frame x).chart =ᶠ[𝓝 (tubeLogPosition x)] placed f'.chart ∘ U.mulVec:=by
    rw [actual];exact agree.symm.comp_tendsto (Cartesian.linear U).continuous.continuousAt.tendsto
  let X:=tubeLogPosition x
  have df : DifferentiableAt ℝ (placed f'.chart) (U.mulVec X):=by
    rw [←mark];exact (f'.chart.smooth.contDiffAt (f'.chart.openSource.mem_nhds f'.chart.hasBase)).differentiableAt (by simp)
  have re:=polar_projector_repose d i U ort _ _ X df eq
  rw [←mark,material_projector_at_mark f' pos inj i] at re
  let B:=vecMulVec (materialColumns f' f'.point i) (materialColumns f' f'.point i)
  let n:=(angularSphereMap U ort (e,0)).val
  have read (v w : V) : dot v ((materialProjectorStress d (placed (g.frame x).chart) i X).mulVec w)=
      dot (U.mulVec v) (B.mulVec (U.mulVec w)):=by
    rw [re];change dotProduct _ _=dotProduct _ _
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,transpose_transpose]
  obtain ⟨nv,et,er,nt,nr⟩:=polar_prism_test_vectors U ort t e pole
  obtain ⟨jt,hz⟩:=bnd _ _ et et nt nt
  have ar:=(bnd _ _ er et nr nt).1
  rw [rad] at jt hz ar
  have loc : X=cyl (b*r) t (Real.cos e*z):=(polar_prism_label_regular b (Real.cos e) (t,r,z) p).2
  change |dot (tubeAngularUnit t) ((materialProjectorStress d (placed (g.frame x).chart) i _).mulVec _)|≤_ ∧
    |dot (tubeRadialUnit t) ((materialProjectorStress d (placed (g.frame x).chart) i _).mulVec _)|≤_ ∧
    |Real.cos e*dot (basisVector 2) ((materialProjectorStress d (placed (g.frame x).chart) i _).mulVec _)|≤_
  rw [←loc,read,read,read]
  refine ⟨jt,ar,?_⟩
  rw [nv] at hz
  change |dotProduct (Real.cos e • U.mulVec (basisVector 2)) (B.mulVec (U.mulVec (tubeAngularUnit t)))|≤_ at hz
  rw [smul_dotProduct,smul_eq_mul] at hz
  exact hz

end
end Ericksen.Plane.Dilation
