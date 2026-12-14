import Ericksen.TiltBalance
import Ericksen.TiltCurl

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Matrix Local Phase Cartesian Compatibility
open scoped ContDiff

/-- Metric profiles on the selected signed, regular branch. -/
structure Profiles where
  A : ℝ → ℝ
  M : ℝ → ℝ
  D : ℝ → ℝ
  k : ℝ
  P : ℝ
  Q : ℝ

namespace Profiles
def l (s : Profiles) (z : ℝ) := deriv s.D z/deriv s.M z
def m (s : Profiles) (z : ℝ) := (s.D z*s.P-s.Q/s.k)/(z*deriv s.M z)
def diagonalTerm (s : Profiles) (z : ℝ) := (s.A z-s.D z)/z
def mixedTerm (s : Profiles) (z : ℝ) := deriv s.M z-2*s.M z/z
def f (s : Profiles) (z : ℝ) := deriv s.A z-s.diagonalTerm z+s.l z*s.mixedTerm z
def g (s : Profiles) (z : ℝ) := s.mixedTerm z+s.l z*(deriv s.D z+s.diagonalTerm z)
def u (s : Profiles) (z : ℝ) := s.mixedTerm z*s.m z+s.diagonalTerm z*s.P
def v (s : Profiles) (z : ℝ) := (deriv s.D z+s.diagonalTerm z)*s.m z+2*s.M z*s.P/z
def jet (s : Profiles) (z : ℝ) : CurlJet :=
  ⟨z,s.P,s.l z,s.m z,deriv s.l z,deriv s.m z,s.f z,s.g z,s.u z,s.v z,deriv s.f z,deriv s.g z,deriv s.u z,deriv s.v z⟩

structure Regular (s : Profiles) (z : ℝ) : Prop where
  nonzero : z≠0
  branch : deriv s.M z≠0
  A : ContDiffAt ℝ 2 s.A z
  M : ContDiffAt ℝ 2 s.M z
  D : ContDiffAt ℝ 2 s.D z

theorem Regular.diff {s : Profiles} {z : ℝ} (h : s.Regular z) :
    DifferentiableAt ℝ s.l z ∧ DifferentiableAt ℝ s.m z ∧ DifferentiableAt ℝ s.f z ∧
    DifferentiableAt ℝ s.g z ∧ DifferentiableAt ℝ s.u z ∧ DifferentiableAt ℝ s.v z := by
  have A := h.A.differentiableAt (by norm_num); have M := h.M.differentiableAt (by norm_num)
  have D := h.D.differentiableAt (by norm_num)
  have d' {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F z) : DifferentiableAt ℝ (deriv F) z :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))).differentiableAt le_rfl
  have dl : DifferentiableAt ℝ s.l z := (d' h.D).div (d' h.M) h.branch
  have dm : DifferentiableAt ℝ s.m z := ((D.mul_const _).sub_const _).div
    (differentiableAt_id.mul (d' h.M)) (mul_ne_zero h.nonzero h.branch)
  have d1 : DifferentiableAt ℝ s.diagonalTerm z := (A.sub D).div differentiableAt_id h.nonzero
  have d2 : DifferentiableAt ℝ s.mixedTerm z := (d' h.M).sub (((differentiableAt_const _).mul M).div differentiableAt_id h.nonzero)
  exact ⟨dl,dm,((d' h.A).sub d1).add (dl.mul d2),d2.add (dl.mul ((d' h.D).add d1)),
    (d2.mul dm).add (d1.mul_const _),(((d' h.D).add d1).mul dm).add
      ((((differentiableAt_const _).mul M).mul_const _).div differentiableAt_id h.nonzero)⟩

theorem solve_longitudinal (s : Profiles) {z a b : ℝ} (h : s.Regular z) (hk : s.k≠0)
    (q : s.Q=s.k*(s.D z*s.P+z*deriv s.D z*a-z*deriv s.M z*b)) :
    b=s.l z*a+s.m z := by
  unfold l m
  field_simp [hk,h.nonzero,h.branch]
  linear_combination deriv s.M z * q

theorem force_reduction (s : Profiles) {z a b r t : ℝ} (hz : z≠0)
    (hb : b=s.l z*a+s.m z) (hr : b=z*r) (ht : a=s.P-z*t) :
    (deriv s.A z*a+deriv s.M z*b+(s.A z-s.D z)*t-2*s.M z*r=s.f z*a+s.u z) ∧
    (deriv s.M z*a+deriv s.D z*b+(s.A z-s.D z)*r+2*s.M z*t=s.g z*a+s.v z) := by
  have R : r=b/z := (eq_div_iff hz).2 (by linarith [mul_comm z r])
  have T : t=(s.P-a)/z := (eq_div_iff hz).2 (by linarith [mul_comm z t])
  rw [R,T,hb]; unfold f g u v diagonalTerm mixedTerm; constructor <;> ring
end Profiles

/-- Reduced equilibrium in a translation-adapted Cartesian chart. All three
balances here act on Cartesian tensors or vectors, before moving-frame expansion. -/
structure QuotientEquilibrium (s : Profiles) (U : Set V) where
  angle : V → ℝ
  shear : V → ℝ
  tilt : V → ℝ
  pressure : V → ℝ
  openSet : IsOpen U
  speed : s.k≠0
  regular : ∀ x∈U,s.Regular (tilt x)
  angleSmooth : ∀ x∈U,ContDiffAt ℝ 2 angle x
  shearSmooth : ∀ x∈U,ContDiffAt ℝ 2 shear x
  tiltSmooth : ∀ x∈U,ContDiffAt ℝ 2 tilt x
  pressureSmooth : ∀ x∈U,ContDiffAt ℝ 2 pressure x
  normalShear : ∀ x∈U,along (normal angle) shear x=tilt x
  tangentShear : ∀ x∈U,along (tangent angle) shear x=0
  forward : ∀ x∈U, vectorDiv (fun z => tilt z • normal angle z) x=s.P
  inverse : ∀ x∈U, vectorDiv (fun z => (s.k*tilt z*s.D (tilt z)) • normal angle z+
    (-s.k*tilt z*s.M (tilt z)) • tangent angle z) x=s.Q
  transverse : ∀ x∈U,pressureBalances (horizontalMetric angle (s.A ∘ tilt) (s.M ∘ tilt) (s.D ∘ tilt)) pressure x

namespace QuotientEquilibrium
variable {s : Profiles} {U : Set V} (q : QuotientEquilibrium s U)

def a := along (normal q.angle) q.tilt
def b := along (tangent q.angle) q.tilt

theorem first_balances {x : V} (hx : x∈U) :
    let z := q.tilt x
    q.b x=z*along (normal q.angle) q.angle x ∧ q.a x=s.P-z*along (tangent q.angle) q.angle x ∧
    q.b x=s.l z*q.a x+s.m z := by
  let z := q.tilt x
  have d := (q.angleSmooth x hx).differentiableAt (by norm_num)
  have r := q.regular x hx
  have n := q.openSet.mem_nhds hx
  have c := shear_connection _ _ _ d (q.shearSmooth x hx)
    (Filter.mem_of_superset n q.normalShear) (Filter.mem_of_superset n q.tangentShear)
  rw [mul_comm] at c
  have eq := longitudinal_balance _ _ _ _ _ _ _ d ((q.tiltSmooth x hx).differentiableAt (by norm_num))
    (r.D.differentiableAt (by norm_num)) (r.M.differentiableAt (by norm_num)) c (q.forward x hx) (q.inverse x hx)
  exact ⟨c,eq.1,s.solve_longitudinal r q.speed eq.2⟩

theorem force_components {x : V} (hx : x∈U) :
    let z := q.tilt x
    along (normal q.angle) q.pressure x=s.f z*q.a x+s.u z ∧
    along (tangent q.angle) q.pressure x=s.g z*q.a x+s.v z := by
  let n := normal q.angle; let t := tangent q.angle; let z := q.tilt x
  have d := (q.tiltSmooth x hx).differentiableAt (by norm_num)
  have w := q.regular x hx
  have A := w.A.differentiableAt (by norm_num); have M := w.M.differentiableAt (by norm_num); have D := w.D.differentiableAt (by norm_num)
  have force := horizontal_force q.angle (s.A ∘ q.tilt) (s.M ∘ q.tilt) (s.D ∘ q.tilt)
    ((q.angleSmooth x hx).differentiableAt (by norm_num)) (A.comp x d) (M.comp x d) (D.comp x d)
  simp only [along_profile _ d A.hasDerivAt,along_profile _ d M.hasDerivAt,along_profile _ d D.hasDerivAt,Function.comp_apply] at force
  obtain ⟨b,a,e⟩ := q.first_balances hx
  obtain ⟨fn,ft⟩ := s.force_reduction w.nonzero e b a
  change divergence _ x=(_ : ℝ) • n x+(_ : ℝ) • t x at force
  dsimp only [QuotientEquilibrium.a,QuotientEquilibrium.b] at fn ft
  rw [fn,ft] at force
  have pr := (pressure_reads_force (q.transverse x hx)).self_of_nhds.2
  have G := angle_frame_gram q.angle x
  have dotc (u v : V) : dot u v=dot v u := dotProduct_comm _ _
  have dotlin (a b : ℝ) (p r v : V) : dot (a • p+b • r) v=a*dot p v+b*dot r v := by
    change dotProduct _ _=_; rw [add_dotProduct,smul_dotProduct,smul_dotProduct]; rfl
  constructor
  · change fderiv ℝ q.pressure x (n x)=_; rw [pr,force,dotlin,G.1,dotc (t x) (n x),G.2.2]; unfold QuotientEquilibrium.a; ring
  · change fderiv ℝ q.pressure x (t x)=_; rw [pr,force,dotlin,G.2.2,G.2.1]; unfold QuotientEquilibrium.a; ring

theorem curl_zero {x : V} (hx : x∈U) : (s.jet (q.tilt x)).curl (q.a x)=0 := by
  let z := q.tilt x; let j := s.jet z
  let n := normal q.angle; let t := tangent q.angle
  let a := q.a; let b := q.b
  have reg := q.regular x hx
  have H := q.openSet.mem_nhds hx
  have br := q.first_balances hx
  have fr := q.force_components hx
  have d := (q.tiltSmooth x hx).differentiableAt (by norm_num)
  have da : DifferentiableAt ℝ a x := ((q.tiltSmooth x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl |>.clm_apply
    (angle_frame_diff _ ((q.angleSmooth x hx).differentiableAt (by norm_num))).1
  have jet (X : V → V) (F G : ℝ → ℝ) (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
      along X (fun y => F (q.tilt y)*a y+G (q.tilt y)) x=
      (deriv F z*a x+deriv G z)*along X q.tilt x+F z*along X a x := by
    have eq := fderiv_add ((hF.comp x d).mul da) (hG.comp x d)
    have v := DFunLike.congr_fun eq (X x)
    change along X (fun y => F (q.tilt y)*a y+G (q.tilt y)) x=along X (fun y => F (q.tilt y)*a y) x+along X (G ∘ q.tilt) x at v
    rw [v]
    change along X (fun y => (F ∘ q.tilt) y*a y) x+_=_
    rw [along_product X (hF.comp x d) da,along_profile X d hF.hasDerivAt,along_profile X d hG.hasDerivAt]
    dsimp only [Function.comp_apply,z]; ring
  obtain ⟨dl,dm,df,dg,du,dv⟩ := reg.diff
  obtain ⟨comm,flat⟩ := tilt_frame_equations _ _ s.P (q.angleSmooth x hx) (q.tiltSmooth x hx) reg.nonzero
    (Filter.mem_of_superset H fun y hy => (q.first_balances hy).1)
    (Filter.mem_of_superset H fun y hy => (q.first_balances hy).2.1)
  have bj : b =ᶠ[𝓝 x] fun y => s.l (q.tilt y)*a y+s.m (q.tilt y) :=
    Filter.mem_of_superset H fun y hy => (q.first_balances hy).2.2
  have nb := (along_eq (X := n) bj).trans (jet n s.l s.m dl dm)
  have tb := (along_eq (X := t) bj).trans (jet t s.l s.m dl dm)
  obtain ⟨na,ta⟩ := j.solves_rates (a x) (b x) _ _ _ _ br.2.2 nb tb comm flat
  have fn : along n q.pressure =ᶠ[𝓝 x] fun y => s.f (q.tilt y)*a y+s.u (q.tilt y) := Filter.mem_of_superset H fun y hy => (q.force_components hy).1
  have ft : along t q.pressure =ᶠ[𝓝 x] fun y => s.g (q.tilt y)*a y+s.v (q.tilt y) := Filter.mem_of_superset H fun y hy => (q.force_components hy).2
  have cl := angle_commutator q.angle q.pressure ((q.angleSmooth x hx).differentiableAt (by norm_num)) (q.pressureSmooth x hx)
  change along n (along t q.pressure) x-along t (along n q.pressure) x= -along n q.angle x*along n q.pressure x-along t q.angle x*along t q.pressure x at cl
  rw [along_eq ft,along_eq fn,jet n _ _ dg dv,jet t _ _ df du,ft.self_of_nhds,fn.self_of_nhds,na,ta] at cl
  have R : along n q.angle x=b x/z := (eq_div_iff reg.nonzero).2 (by linear_combination -br.1)
  have S : along t q.angle x=(s.P-a x)/z := (eq_div_iff reg.nonzero).2 (by linear_combination br.2.1)
  rw [R,S] at cl
  change (j.dg*a x+j.dv)*a x+j.g*j.normalRate (a x)-((j.df*a x+j.du)*b x+j.f*j.tangentRate (a x))=
    -(b x/j.τ)*(j.f*a x+j.u)-((j.P-a x)/j.τ)*(j.g*a x+j.v) at cl
  have be : b x=j.transverse (a x) := br.2.2
  rw [be] at cl
  change j.curl (a x)=0; unfold CurlJet.curl
  linear_combination cl

theorem level_constancy {S : Set V} {z : ℝ} (connected : IsPreconnected S) (inside : S ⊆ U)
    (level : ∀ x∈S,q.tilt x=z) (nonzero : (s.jet z).leading≠0) :
    ∀ x∈S,∀ y∈S,q.a x=q.a y ∧ q.b x=q.b y := by
  let j := s.jet z
  have ct : ContinuousOn q.a S := fun x hx =>
    ((((q.tiltSmooth x (inside hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).clm_apply
      (angle_frame_diff _ ((q.angleSmooth x (inside hx)).differentiableAt (by norm_num))).1).continuousAt.continuousWithinAt
  have ca := constant_on_level connected q.a ct nonzero (B := (j.curl 1-j.curl (-1))/2) (C := j.curl 0) (by
    intro x hx
    have zc := q.curl_zero (inside hx); rw [level x hx] at zc
    have nz : z≠0 := by rw [← level x hx]; exact (q.regular x (inside hx)).nonzero
    exact (j.curl_quadratic nz _).symm.trans zc)
  intro x hx y hy
  refine ⟨ca _ hx _ hy,?_⟩
  rw [(q.first_balances (inside hx)).2.2,(q.first_balances (inside hy)).2.2,level x hx,level y hy,ca x hx y hy]

end QuotientEquilibrium
end
end Ericksen.Tilt
