import Ericksen.RankCompatibility

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes
open scoped ContDiff

/-- Gram in the material Cartesian gradient frame, evaluated at the same point. -/
def materialSphereGram (T : V → Mat) (p x : V) := BlockStress.conjugate (coneFrame T p x) (T x)

/-- The signed shear in the material oriented gradient frame. -/
def materialSphereShear (T : V → Mat) (p x : V) := signedAngularShear (materialSphereGram T p x)

/-- The same physical radius ray gives the same (u,s) in every orthogonal
frame, whether or not the angular gradient is nonzero. -/
theorem physical_rank_coordinates (T : V → Mat) (p : V) {r : ℝ} (hr : 0<r) (E : Mat) (ort : E.transpose*E=1) :
    let x:=p+r • E 0
    rankCoordinates T p r E=(coneReading T p x,(coneSpeed T p x)^2) := by
  intro x
  have h:=cone_gradient_readings T p hr E ort
  exact Prod.ext h.1.symm h.2.2.symm

/-- Gram and both invariant readings in the Cartesian gradient frame. -/
theorem canonical_gram_coordinates (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x) :
    let B:=coneFrame T p x
    let G:=materialSphereGram T p x
    sphereGram T p (coneRadius p x) B=G ∧ G 0 0=coneReading T p x ∧ gradientSquare G=(coneSpeed T p x)^2 := by
  intro B G
  obtain ⟨ort,pt,_⟩:=cone_frame_orthogonal T p x hr hv
  have eu : sphereGram T p (coneRadius p x) B=G:=by change BlockStress.conjugate B (T (p+coneRadius p x • B 0))=_;rw [←pt];rfl
  have h:=cone_gradient_readings T p hr B ort
  change coneReading T p (p+coneRadius p x • B 0)=_ ∧ _ at h
  rw [←pt,eu] at h
  exact ⟨eu,h.1.symm,h.2.2.symm⟩

/-- The signed physical shear is differentiable on regular rays,
including points where its sign is negative. -/
theorem material_shear_regular (T : V → Mat) (p x : V) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x) (nu : coneReading T p x≠0) :
    DifferentiableAt ℝ (materialSphereShear T p) x := by
  let B:=coneFrame T p
  let G:=materialSphereGram T p
  have R:=(cone_frame_regular T p x hr hv reg).2.2.2
  have row (i j : Fin 3) : DifferentiableAt ℝ (fun z=>B z i j) x:=(contDiffAt_pi.mp (R i) j).differentiableAt (by decide)
  have dG (i j : Fin 3) : DifferentiableAt ℝ (fun z=>G z i j) x := by
    have eq : (fun z=>G z i j)=fun z=>readTensor (T z) (B z i) (B z j):=funext fun z=>conjugate_reading _ _ _ _
    rw [eq];unfold readTensor
    exact DifferentiableAt.sum fun a _=>DifferentiableAt.sum fun b _=>((row i a).mul (row j b)).mul ((reg a b).differentiableAt (by decide))
  obtain ⟨_,eu,es⟩:=canonical_gram_coordinates T p x hr hv
  change G x 0 0=coneReading T p x at eu
  change gradientSquare (G x)=(coneSpeed T p x)^2 at es
  have n0 : G x 0 0≠0:=eu ▸ nu
  have nz : gradientSquare (G x)≠0:=es ▸ pow_ne_zero 2 hv.ne'
  have dw (a : Fin 2) : DifferentiableAt ℝ (fun z=>angularCovector (G z) a) x:=(differentiableAt_const (2:ℝ)).mul (dG a.succ 0)
  have ds : DifferentiableAt ℝ (fun z=>gradientSquare (G z)) x:=DifferentiableAt.sum fun a _=>(dw a).pow 2
  have H (a b : Fin 2) : DifferentiableAt ℝ (fun z=>angularShape (G z) a b) x := by
    unfold angularShape;simp only [div_eq_mul_inv]
    exact ((dG a.succ b.succ).sub (((dG a.succ 0).mul (dG b.succ 0)).mul ((dG 0 0).inv n0))).mul ((dG 0 0).inv n0)
  change DifferentiableAt ℝ (fun z=>signedAngularShear (G z)) x
  unfold signedAngularShear;simp only [div_eq_mul_inv]
  exact (((((dw 0).pow 2).sub ((dw 1).pow 2)).mul (H 0 1)).add (((dw 0).mul (dw 1)).mul ((H 1 1).sub (H 0 0)))).mul (ds.inv nz)

/-- The physical canonical frame simultaneously realizes M² and both
signed Cramer slope laws under the actual invariant and equilibrium data. -/
theorem canonical_cramer_equations (T : V → Mat) (p x : V) (L K S U : ℝ) (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x)
    (good : (coneReading T p x,(coneSpeed T p x)^2)∈regularRankValues L K)
    (sym : (T x).transpose=T x) (vol : (T x).det=1) (tr : (T x).trace=L) (inv : (T x).adjugate.trace=K)
    (sys : regularFrameSystem T p (coneRadius p x) (coneFrame T p x) L K S U) :
    let u:=coneReading T p x;let v:=coneSpeed T p x;let w:=(u,v^2)
    materialSphereShear T p x^2=shearSquare L K u w.2 ∧
    along (sphereField T p 0) (coneSpeed T p) x=pressureProfile L K S U 0 w ∧
    along (sphereField T p 1) (coneSpeed T p) x=materialSphereShear T p x*pressureProfile L K S U 1 w := by
  let B:=coneFrame T p x;let G:=materialSphereGram T p x;let M:=materialSphereShear T p x
  obtain ⟨ort,pt,_⟩:=cone_frame_orthogonal T p x hr hv
  obtain ⟨gr,eu,es⟩:=canonical_gram_coordinates T p x hr hv
  change G 0 0=coneReading T p x at eu
  change gradientSquare G=(coneSpeed T p x)^2 at es
  have gr' : sphereGram T p (coneRadius p x) B=G:=gr
  obtain ⟨nu,ps,nh,nd⟩:=good
  have law:=orthogonal_gram_data (T:=T x) sym vol ort
  have gt : G.trace=L:=(OrbitPair.trace_orthogonal B _ ort).trans tr
  have gi : G.adjugate.trace=K:=by change (BlockStress.conjugate B (T x)).adjugate.trace=K;rw [BlockStress.adjugate_conj B _ ort];exact (OrbitPair.trace_orthogonal B _ ort).trans inv
  have sq:=(regular_parallel_shape G L K law.1 law.2 gt gi (eu ▸ nu) (es ▸ ps.ne')).1
  change M^2=shearSquare L K (G 0 0) (gradientSquare G) at sq
  rw [eu,es] at sq
  have nm : M≠0:=by intro z;apply nh;rw [←sq,z];norm_num
  have a:=canonical_angular_readings T p x hr hv
  have h:=sys (a.1 ▸ hv) a.2 (gr ▸ nm)
  change sphericalSystemB L K _ _ _ _ _ _ _ at h
  rw [gr',eu,es] at h
  obtain ⟨ah,bh⟩:=rank_cramer_slopes _ _ _ _ _ _ _ _ _ nm sq nd h
  exact ⟨sq,(sphere_speed_rates T p x hr hv reg 0).trans ah,
    (sphere_speed_rates T p x hr hv reg 1).trans (((div_eq_iff nm).mp bh).trans (mul_comm ..))⟩

end
end Ericksen.Plane.Dilation
