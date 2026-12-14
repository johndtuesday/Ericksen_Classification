import Ericksen.PolarCompletePrincipalLine
namespace Ericksen.Plane.Dilation
noncomputable section
open Filter Set Topology Local Cartesian Phase Frame Compatibility Matrix CylinderModes ScrewExterior AmbientGerm KillingFlow OrbitPair

/-- Multiplying a differentiable director by a scalar field multiplies
its helicity by the square of the scalar, including at scalar zeros. -/
theorem pole_helicity_smul {A : V → V} {s : V → ℝ} {x : V} (ds : DifferentiableAt ℝ s x) (da : DifferentiableAt ℝ A x) :
    directorHelicity (fun z=>s z • A z) x=(s x)^2*directorHelicity A x := by
  change dot (s x • A x) (directorCurl _ x)=_ * dot (A x) (directorCurl A x)
  rw [director_curl_smul s A ds da]
  simp [dot,Fin.sum_univ_three,cross_apply];ring

/-- A scalar computed from differentiated projector columns, independent of any director sign. -/
def poleProjectorHelicity (P : V → Mat) (x : V) : ℝ := ∑ k,directorHelicity (fun z=>P z k) x

/-- Summing the helicities of the three projector rows gives the ordinary
helicity of any differentiable unit director representing the projector germ. -/
theorem pole_helicity_of_projector_germ {P : V → Mat} {A : V → V} {x : V}
    (dyad : P =ᶠ[𝓝 x] fun z=>vecMulVec (A z) (A z)) (da : DifferentiableAt ℝ A x) (unit : dot (A x) (A x)=1) :
    poleProjectorHelicity P x=directorHelicity A x := by
  have row (k : Fin 3) : directorHelicity (fun z=>P z k) x=(A x k)^2*directorHelicity A x := by
    have he : (fun z=>P z k) =ᶠ[𝓝 x] fun z=>A z k • A z := dyad.mono fun z hz=>congrFun hz k
    have eq (j : Fin 3) := (he.fun_comp (fun v=>v j)).fderiv_eq (𝕜:=ℝ)
    dsimp only [Function.comp_def] at eq
    have val:=he.self_of_nhds
    have rep:=pole_helicity_smul (differentiableAt_pi.mp da k) da
    convert rep using 1
    unfold directorHelicity partialD
    simp only [val,eq]
  simp only [poleProjectorHelicity,row,←Finset.sum_mul]
  have sum : ∑ k,(A x k)^2=1:=by simpa [dot,pow_two] using unit
  rw [sum,one_mul]

/-- Helicity is determined by the germ of the projector stress as a Cartesian field. -/
theorem pole_projector_helicity_congr {P Q : V → Mat} {x : V} (eq : P =ᶠ[𝓝 x] Q) :
    poleProjectorHelicity P x=poleProjectorHelicity Q x := by
  apply Finset.sum_congr rfl;intro k _
  have val:=eq.self_of_nhds
  have jet (a : Fin 3):=(eq.fun_comp (fun M => M k a)).fderiv_eq (𝕜:=ℝ)
  dsimp only [Function.comp_def] at jet
  simp only [directorHelicity,partialD,val,jet]

/-- The helicity attached to each independently marked radius-coordinate chart. -/
def poleRadiusHelicity {d c q U w S} (g : DevelopedPolarFamily d c q U w S) (j : Fin 3) (x : V) : ℝ :=
  let f:=g.frame (poleRadiusLabel x)
  directorHelicity (poleDirector f j) f.chart.base.coords

/-- On a neighborhood of a positive-radius lift, the moving chart helicity
is the helicity of the single fixed director evaluated at the moving Cartesian point. -/
theorem pole_radius_helicity_germ {d c q U w S} (g : DevelopedPolarFamily d c q U w S)
    (pos : ∀ j,0<d j) (inj : Function.Injective d) (j : Fin 3) (x : V) (px : 0<x 0) :
    let f:=g.frame (poleRadiusLabel x)
    poleRadiusHelicity g j =ᶠ[𝓝 x] fun z=>directorHelicity (poleDirector f j) (cyl (z 0) (z 1) (z 2)) := by
  intro f
  have coord (k : Fin 3) : ContinuousAt (fun z : V=>z k) x:=(continuous_apply k).continuousAt
  have lab : ContinuousAt poleRadiusLabel x := by
    apply continuousAt_pi.mpr;intro k;fin_cases k
    exacts [(coord 0).log px.ne',coord 1,coord 2]
  let T (a : BasedFrame d):=materialProjectorStress d (placed a.chart) j
  have proj (a : BasedFrame d) :
      poleProjectorHelicity (T a) =ᶠ[𝓝 a.chart.base.coords] directorHelicity (poleDirector a j) := by
    have td : T a =ᶠ[𝓝 a.chart.base.coords] fun z=>vecMulVec (poleDirector a j z) (poleDirector a j z):=
      (pole_director_germ pos inj a).mono fun z h=>h.2 j
    filter_upwards [td.eventuallyEq_nhds,(pole_director_two pos inj a j).eventually (by decide),pole_director_germ pos inj a] with z dyad reg hz
    exact pole_helicity_of_projector_germ dyad (reg.differentiableAt (by decide)) (by simpa using hz.1 j j)
  have fx:=proj f
  change _ =ᶠ[𝓝 (g.frame (poleRadiusLabel x)).chart.base.coords] _ at fx
  rw [g.mark] at fx
  filter_upwards [lab.tendsto.eventually (g.coherent (poleRadiusLabel x)),
    (tube_log_position_smooth.continuous.continuousAt.comp lab).tendsto.eventually fx,
    (coord 0).eventually (lt_mem_nhds px)] with z same fixed pz
  let a:=g.frame (poleRadiusLabel z)
  have moving:=(proj a).self_of_nhds
  have mk : a.chart.base.coords=tubeLogPosition (poleRadiusLabel z):=g.mark _
  rw [mk] at moving
  have transfer:=pole_projector_helicity_congr ((material_projector_force_germ d j same).1)
  have position : tubeLogPosition (poleRadiusLabel z)=cyl (z 0) (z 1) (z 2):=by simp [tubeLogPosition,poleRadiusLabel,Real.exp_log pz]
  change directorHelicity (poleDirector a j) a.chart.base.coords=_
  rw [mk,←moving,←position]
  exact transfer.trans fixed

/-- Actual material projector pressure and the signed dyad germ supply
own-line helicity transport at every physical mark. -/
theorem pole_material_helicity_own_line {d} (pos : ∀ j,0<d j) (inj : Function.Injective d) (f : BasedFrame d) (j : Fin 3) :
    let A:=poleDirector f j;let x:=f.chart.base.coords
    along A (directorHelicity A) x= -2*vectorDiv A x*directorHelicity A x := by
  intro A x
  have data:=pole_director_germ pos inj f
  obtain ⟨p,bal⟩:=material_projector_pressure f.chart f.inc d j
  have eq : materialProjectorStress d (placed f.chart) j =ᶠ[𝓝 x] Tilt.tensor A A:=
    data.mono fun z h=>h.2 j
  apply director_own_line (pole_director_two pos inj f j) (data.mono (fun z h=>by simpa using h.1 j j))
  exact ⟨p,by filter_upwards [bal,stress_div_germ eq] with z hz same;exact ⟨hz.1,fun i=>by rw [←same];exact hz.2 i⟩⟩
end
end Ericksen.Plane.Dilation
