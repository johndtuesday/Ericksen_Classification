import Ericksen.NonnullPoleCoframe
namespace Ericksen.OneTwist
open Set Filter Topology Matrix Ericksen.Local Ericksen.Local.Cartesian Ericksen.Frame Ericksen.Plane Ericksen.Compatibility
noncomputable section

/-- Tangential differential of the centered moving chart in the original
principal frame, including both clock and spectral normalizations. -/
theorem centered_pole_frame_readings {L : Fin 3 → V → ℝ} {t y : V} {X : V → V}
    {n i j : Fin 3} {h T : ℝ → ℝ} {g : ℝ}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (reg : ∀ k,AnalyticAt ℝ (L k) y)
    (aT : AnalyticAt ℝ T (y n)) (ah : AnalyticAt ℝ h (y n)) (dt : HasDerivAt T (h (y n)) (y n))
    (ng : g≠0) (nh : h (y n)≠0) (az : AnalyticAt ℝ (properPoleHeight L t n i j X) y)
    (zi : pd i (properPoleHeight L t n i j X) y=poleCompanionEntry L n i j (-t j) y)
    (zj : pd j (properPoleHeight L t n i j X) y=poleCompanionEntry L n j i (t i) y) :
    let D:=properPoleMap n T h g (netLapse L n) (properPoleHeight L t n i j X)
    let a:=netLapseForm L n i y
    let b:=netLapseForm L n j y
    ∀ v : V,v n=0 →
      let u:=netLapse L i y*v i
      let w:=netLapse L j y*v j
      fderiv ℝ D y v= ![0,(a*u+b*w)/h (y n),(-t j*b*u+t i*a*w)/(g*h (y n))] := by
  intro D a b v hv u w
  have row:=(proper_pole_map_jet (l:=netLapse L n) aT ah (reg n).rexp' az ng nh dt).2.2 v hv
  rw [pole_tangent_read n i j ij ni nj _ y v hv,pole_tangent_read n i j ij ni nj _ y v hv,
    zi,zj,net_pd_from_frame L i (netLapse L n),net_pd_from_frame L j (netLapse L n)] at row
  rw [row]
  dsimp [a,b,u,w,poleCompanionEntry,netLapseForm]
  ring_nf

/-- The signed orthonormal moving chart, centered along the actual
proper field. The spatial coordinate rows are explicit on every nearby
leaf, and the clock has positive derivative. Both chart directions are analytic. -/
def centeredPoleChart (L : Fin 3 → V → ℝ) (t : V) (X : V → V) (n i j : Fin 3) (p : V)
    (e f g : ℝ) (h T : ℝ → ℝ) (K : PartialHomeomorph V V) : Prop :=
  (K : V → V)=properPoleMap n T h g (netLapse L n) (properPoleHeight L t n i j X) ∧
  p∈K.source ∧ AnalyticAt ℝ (K : V → V) p ∧ AnalyticAt ℝ K.symm (K p) ∧
  e^2=1 ∧ f^2=1 ∧ 0<g ∧ t i*t j=e*f*g^2 ∧ AnalyticAt ℝ h (p n) ∧ AnalyticAt ℝ T (p n) ∧
  (∀ᶠ s in 𝓝 (p n),0<h s ∧ HasDerivAt T (h s) s) ∧
  ∀ᶠ y in 𝓝 p,let J:=fderiv ℝ (K : V → V) y
    0<(K y) 1 ∧ netLapseNorm L t n i j y=e*(h (y n))^2 ∧
    J (X y)= ![0,-(K y) 1,-(K y) 2] ∧ (∀ v,J v 0=h (y n)*v n) ∧
    ∀ v : V,v n=0 →
      let u:=netLapse L i y*v i
      let w:=netLapse L j y*v j
      J v= ![0,(netLapseForm L n i y*u+netLapseForm L n j y*w)/h (y n),
        (-t j*netLapseForm L n j y*u+t i*netLapseForm L n i y*w)/(g*h (y n))] ∧
      u^2/t i+w^2/t j=e*(J v 1)^2+f*(J v 2)^2

/-- Invertibility of the moving chart follows from its time row and the
two spatial rows. Either sign of the spatial determinant is allowed. -/
theorem centered_pole_jacobian {D : V → V} {p : V} {n i j : Fin 3} {h g A B a b U W : ℝ}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nh : h≠0) (nu : U≠0) (nw : W≠0)
    (ng : g≠0) (nn : a*A^2+b*B^2≠0) (time : ∀ v,fderiv ℝ D p v 0=h*v n)
    (row : ∀ v : V,v n=0 → fderiv ℝ D p v= ![0,(A*(U*v i)+B*(W*v j))/h,
      (-b*B*(U*v i)+a*A*(W*v j))/(g*h)]) : (jac D p).det≠0 := by
  have zero (v : V) (hv : fderiv ℝ D p v=0) : v=0 := by
    have vn:=time v
    rw [hv] at vn
    have n0 : v n=0 := (mul_eq_zero.mp vn.symm).resolve_left nh
    have r:=row v n0
    rw [hv] at r
    have z1:=congrFun r.symm 1
    have z2:=congrFun r.symm 2
    change _/h=0 at z1;change _/(g*h)=0 at z2
    obtain ⟨i0,j0⟩:=proper_pole_rows_injective nn ((div_eq_zero_iff.mp z1).resolve_right nh)
      ((div_eq_zero_iff.mp z2).resolve_right (mul_ne_zero ng nh))
    have ei:=(mul_eq_zero.mp i0).resolve_left nu
    have ej:=(mul_eq_zero.mp j0).resolve_left nw
    rw [←pole_axes_expand n i j ij ni nj v,n0,ei,ej]
    exact (poleAxes n i j).map_zero
  refine isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_))
  have eq : (jac D p).mulVec=fderiv ℝ D p := funext (mat_action _ _)
  rw [eq]
  intro u v huv
  exact sub_eq_zero.mp (zero (u-v) (by rw [map_sub,huv,sub_self]))

/-- Construct a signed orthonormal analytic development on a nonnull
principal germ from parallel lapse, its measured proper-field weights, and
the two common-rate equations. The height needs no freely chosen origin. -/
theorem centered_pole_development {L : Fin 3 → V → ℝ} {t w p : V} {X : V → V} {n i j : Fin 3}
    (ij : i≠j) (ni : n≠i) (nj : n≠j) (nz : ∀ m,m≠n → t m≠0) (inj : Function.Injective w)
    (reg : ∀ k,AnalyticAt ℝ (L k) p) (ax : AnalyticAt ℝ X p)
    (law : ∀ᶠ y in 𝓝 p,netCommonRate L w X 1 y) (tangent : ∀ᶠ y in 𝓝 p,X y n=0)
    (lapse : ∀ᶠ y in 𝓝 p,along X (netLapse L n) y= -netLapse L n y)
    (fixed : ∀ᶠ y in 𝓝 p,∀ k,along X (netLapseForm L n k) y=0)
    (hess : ∀ᶠ y in 𝓝 p,netPoleHessianZero L t n i j y) (nonnull : netLapseNorm L t n i j p≠0) :
    ∃ e f g h T K,centeredPoleChart L t X n i j p e f g h T K := by
  obtain ⟨e,h,T,se,ah,aT,time,square⟩:=nonnull_pole_clock ij ni nj nz reg hess nonnull
  let Z:=properPoleHeight L t n i j X
  obtain ⟨az,height⟩:=proper_height_readings ij ni nj nz inj reg ax law tangent fixed hess
  have prod:=mul_ne_zero (nz i ni.symm) (nz j nj.symm)
  obtain ⟨σ,G,sσ,_,sqrt⟩:=pole_signed_root (s:=(0:ℝ)) (q:=fun _=>t i*t j) analyticAt_const prod
  let g:=G 0
  let f:=e*σ
  have pg : 0<g:=sqrt.self_of_nhds.1
  have sf : f^2=1 := by dsimp [f];rw [mul_pow,se,sσ,one_mul]
  have weight : t i*t j=e*f*g^2 := by
    rw [sqrt.self_of_nhds.2];dsimp [f,g];linear_combination -σ*(G 0)^2*se
  let D:=properPoleMap n T h g (netLapse L n) Z
  have lim:=(continuous_apply n).continuousAt (x:=p) |>.tendsto
  have jet := (lim.eventually (time.and (ah.eventually_analyticAt.and aT.eventually_analyticAt))).and
    ((eventually_all.mpr (fun k=>(reg k).eventually_analyticAt)).and (az.eventually_analyticAt.and height))
  have facts : ∀ᶠ y in 𝓝 p,AnalyticAt ℝ D y ∧ (∀ v,fderiv ℝ D y v 0=h (y n)*v n) ∧
      (∀ v : V,v n=0 → let u:=netLapse L i y*v i;let w:=netLapse L j y*v j
        fderiv ℝ D y v= ![0,(netLapseForm L n i y*u+netLapseForm L n j y*w)/h (y n),
          (-t j*netLapseForm L n j y*u+t i*netLapseForm L n i y*w)/(g*h (y n))]) ∧
      fderiv ℝ D y (X y)= ![0,-D y 1,-D y 2] := by
    filter_upwards [jet,tangent,lapse] with y hy normal lx
    obtain ⟨⟨⟨ph,dt⟩,hyh,hyt⟩,sm,hyz,zi,zj,xz⟩:=hy
    have rr:=proper_pole_map_jet (l:=netLapse L n) hyt hyh (sm n).rexp' hyz pg.ne' ph.ne' dt
    refine ⟨rr.1,rr.2.1,centered_pole_frame_readings ij ni nj sm hyt hyh dt pg.ne' ph.ne' hyz zi zj,?_⟩
    rw [show fderiv ℝ D y (X y)=_ from rr.2.2 _ normal]
    change fderiv ℝ _ y (X y)=_ at lx xz
    rw [lx,xz];simp [D,properPoleMap,Z,neg_div]
  obtain ⟨a,first,rows,_⟩:=facts.self_of_nhds
  have det := centered_pole_jacobian ij ni nj (time.self_of_nhds.1.ne') (Real.exp_ne_zero (L i p))
    (Real.exp_ne_zero (L j p)) pg.ne' nonnull first rows
  obtain ⟨K,eq,src,inv⟩:=null_analytic_coordinate_inverse a det
  refine ⟨e,f,g,h,T,K,eq,src,eq ▸ a,eq ▸ inv,se,sf,pg,weight,ah,aT,time,?_⟩
  rw [eq]
  filter_upwards [facts,square,lim.eventually time] with y hy norm ht
  refine ⟨div_pos (Real.exp_pos _) ht.1,norm,hy.2.2.2,hy.2.1,?_⟩
  intro v hv u w
  have rr:=hy.2.2.1 v hv
  refine ⟨rr,?_⟩
  rw [rr]
  exact (proper_pole_coframe_algebra (nz i ni.symm) (nz j nj.symm) ht.1.ne' pg.ne' se sf norm weight u w).1

end
end Ericksen.OneTwist
