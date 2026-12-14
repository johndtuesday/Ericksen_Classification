import Ericksen.UniaxialTwistTransport
namespace Ericksen.Repeated
open Set Filter Topology Matrix Ericksen.Local Ericksen.Frame Ericksen.Compatibility Ericksen.Phase
  Ericksen.Plane Ericksen.Plane.Dilation
noncomputable section

/-- The normal trace equation eliminates twist on an actual adapted frame.
It also forces the horizontal shape determinant to vanish on the germ. -/
theorem uniaxial_frame_exclusion {e : Fin 3 → V → V} {F : V → V} {q : ℝ} {z : V} {p : V → ℝ}
    (pos : 0<q) (distinct : q≠1) (se : ∀ i,ContDiffAt ℝ 3 (e i) z) (sf : ContDiffAt ℝ 3 F z)
    (gr : ∀ᶠ y in 𝓝 z,gram (fun i=>e i y) (fun _=>1))
    (metric : ∀ᶠ y in 𝓝 z,pullMetric F y=1+(q-1) • vecMulVec (e 2 y) (e 2 y))
    (bal : pressureBalances (fun y=>vecMulVec (e 2 y) (e 2 y)) p z) :
    let b:=measured e (fun _=>1)
    ∀ᶠ y in 𝓝 z,b y 2=0 ∧ 4*b y 3*b y 7=(b y 4+b y 6)^2 := by
  intro b
  have physical:=uniaxial_physical_rows pos.ne' se sf gr metric bal
  have ss : ∀ᶠ y in 𝓝 z,∀ i,ContDiffAt ℝ 3 (e i) y :=
    Filter.eventually_all.mpr fun i=>(se i).eventually (by decide)
  have reg : ∀ᶠ y in 𝓝 z,ContDiffAt ℝ 2 p y := by
    filter_upwards [ss,eventually_eventually_nhds.mpr bal] with y s h
    exact director_pressure_regular ((s 2).of_le (by decide)) h
  have hb (y) (g : gram (fun i=>e i y) (fun _=>1)) :=
    measured_brackets e (fun _=>1) (fun _=>one_ne_zero) y g 0 1
  have rates : ∀ᶠ y in 𝓝 z,let C:=fun u=>b u 2
      along (e 0) C y=2*C y*along (e 0) p y ∧ along (e 1) C y=2*C y*along (e 1) p y ∧
      along (e 2) C y= -2*C y*along (e 2) p y := by
    filter_upwards [physical.eventually_nhds,gr,ss,reg] with y phys g s sp
    have R:=normal_bracket_rates distinct (fun i=>(s i).differentiableAt (by decide)) sp (hb y g)
      phys.self_of_nhds.1 (phys.mono fun _ h=>h.2)
    simpa only [phys.self_of_nhds.2] using R
  have vanish : ∀ᶠ y in 𝓝 z,b y 2=0 ∨ b y 3+b y 7=0 := by
    filter_upwards [rates.eventually_nhds,gr,ss,reg,physical] with y R g s sp ph
    have V:=normal_twist_times_divergence (fun i=>(s i).differentiableAt (by decide))
      (measured_brackets_C2 s 2) sp (hb y g) R
    simpa only [ph.2] using V
  filter_upwards [vanish.eventually_nhds,physical,ss] with y V ph s
  have hC : b y 2=0 := by
    by_contra active
    have db (i : Fin 9) : DifferentiableAt ℝ (fun u=>b u i) y := (measured_brackets_C2 s i).differentiableAt (by decide)
    have zero : (fun u=>b u 3+b u 7) =ᶠ[𝓝 y] fun _=>0 := by
      filter_upwards [V,(db 2).continuousAt.eventually_ne active] with u h k using h.resolve_left k
    have der:=DFunLike.congr_fun (((db 3).hasFDerivAt.add (db 7).hasFDerivAt).fderiv.symm.trans zero.fderiv_eq) (e 2 y)
    have trace:=uniaxial_normal_trace pos.ne' distinct ph.1
    change 2*(along (e 2) (fun u=>b u 3) y+along (e 2) (fun u=>b u 7) y)+2*(b y 3)^2+(b y 4+b y 6)^2+2*(b y 7)^2+q*(b y 2)^2=0 at trace
    have sum : along (e 2) (fun u=>b u 3) y+along (e 2) (fun u=>b u 7) y=0 := by simpa [along] using der
    rw [sum] at trace
    nlinarith only [trace,sq_nonneg (b y 3),sq_nonneg (b y 4+b y 6),sq_nonneg (b y 7),mul_pos pos (sq_pos_of_ne_zero active)]
  refine ⟨hC,?_⟩
  have sdet:=uniaxial_horizontal_gauss pos.ne' distinct ph.1
  change 4*b y 3*b y 7-(b y 4+b y 6)^2=3*q*(b y 2)^2 at sdet
  rw [hC] at sdet;linarith

/-- The adapted normal bracket vanishes exactly when the director helicity
vanishes. The orthonormal frame may have either orientation. -/
theorem normal_bracket_zero_iff_helicity {e : Fin 3 → V → V} {z : V}
    (gr : ∀ᶠ y in 𝓝 z,gram (fun i=>e i y) (fun _=>1)) (de : ∀ i,DifferentiableAt ℝ (e i) z) :
    measured e (fun _=>1) z 2=0 ↔ directorHelicity (e 2) z=0 := by
  let A : V → Mat:=fun y a i=>e i y a
  have col (i : Fin 3) : principalColumn A i=e i := by funext y a;exact principalColumn_apply .. 
  have orth : ∀ᶠ y in 𝓝 z,(A y).transpose*A y=1 := by
    filter_upwards [gr] with y hy
    ext i j;simpa [A,Matrix.mul_apply,Matrix.one_apply] using hy i j
  have tw:=principal_twist_helicity orth (fun i=>col i ▸ de i) 2
  change dot (principalColumn A 2 z) (bracket (principalColumn A 0) (principalColumn A 1) z)=_ at tw
  simp only [col] at tw
  have m : measured e (fun _=>1) z 2=dot (e 2 z) (bracket (e 0) (e 1) z) := by
    change dotProduct (bracket (e 0) (e 1) z) (e 2 z)/1=_
    rw [div_one,dotProduct_comm];rfl
  have vol : signedRulerVolume (fun i=>e i z)≠0 := by
    have s:=signed_ruler_volume_sq _ gr.self_of_nhds;intro h;rw [h] at s;norm_num at s
  rw [m,tw];simp [vol]
end
end Ericksen.Repeated
