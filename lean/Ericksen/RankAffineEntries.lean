import Ericksen.RankMetricCalculus

namespace Ericksen.Plane.Dilation
noncomputable section
open Set Filter Topology Local Cartesian Phase Frame Matrix Compatibility CylinderModes

/-- Recover the three angular entries of the actual Gram matrix in a
gradient-adapted frame. The signed mixed entry keeps its orientation. -/
theorem rank_adapted_entries (G : Mat) (u v L K : ℝ)
    (sym : G.transpose=G) (vol : G.det=1) (tr : G.trace=L) (inv : G.adjugate.trace=K)
    (rad : G 0 0=u) (nu : u≠0) (nv : v≠0)
    (w0 : angularCovector G 0=v) (w1 : angularCovector G 1=0) :
    let D:=transverseShape L K u (v^2)
    G 1 0=v/2 ∧ G 2 0=0 ∧ G 2 2=u*D ∧ G 1 2=u*signedAngularShear G ∧ G 1 1=L-u-u*D := by
  intro D
  have s : gradientSquare G=v^2:=by simp [gradientSquare,Fin.sum_univ_two,w0,w1]
  have rec:=regular_parallel_shape G L K sym vol tr inv (rad ▸ nu) (s ▸ pow_ne_zero 2 nv)
  dsimp only at rec
  have t:=rec.2.2.2
  have m:=rec.2.2.1
  rw [w0,w1,rad,s] at t m
  have tt : angularShape G 1 1=D:=by
    dsimp [D];convert t using 1;field_simp [nv]
  have mm : angularShape G 0 1=signedAngularShear G:=by
    convert m using 1;field_simp [nv]
  change 2*G 1 0=v at w0
  change 2*G 2 0=0 at w1
  have zero : G 2 0=0:=by linarith
  change (G 2 2-G 2 0*G 2 0/G 0 0)/G 0 0=D at tt
  change (G 1 2-G 1 0*G 2 0/G 0 0)/G 0 0=signedAngularShear G at mm
  rw [zero,rad] at tt mm
  simp only [mul_zero,zero_div,sub_zero] at tt mm
  have h22: G 2 2=u*D:=by rw [(div_eq_iff nu).mp tt];ring
  have h12: G 1 2=u*signedAngularShear G:=by rw [(div_eq_iff nu).mp mm];ring
  have traceEq : G 0 0+G 1 1+G 2 2=L:=by simpa [Matrix.trace,Fin.sum_univ_three] using tr
  exact ⟨by linarith,zero,h22,h12,by rw [rad,h22] at traceEq;linarith⟩

/-- Both physical speed slopes at affine pressure values are the entries
of twice the tangential part of G − uI in the canonical gradient frame. -/
theorem rank_rates_as_entries (T : V → Mat) (p x : V) (L K : ℝ)
    (hr : 0<coneRadius p x) (hv : 0<coneSpeed T p x)
    (reg : ∀ i j,ContDiffAt ℝ 2 (fun y=>T y i j) x)
    (good : (coneReading T p x,(coneSpeed T p x)^2)∈regularRankValues L K)
    (sym : (T x).transpose=T x) (vol : (T x).det=1) (tr : (T x).trace=L) (inv : (T x).adjugate.trace=K)
    (sys : regularFrameSystem T p (coneRadius p x) (coneFrame T p x) L K (2*L) (2*K)) :
    let G:=materialSphereGram T p x;let u:=coneReading T p x;let v:=coneSpeed T p
    along (sphereField T p 0) v x=2*(G 1 1-u) ∧ along (sphereField T p 1) v x=2*G 1 2 ∧
      G 1 2≠0 ∧ G 1 0=v x/2 ∧ G 2 0=0 ∧ G.trace=L ∧ G 0 0=u := by
  intro G u v
  let B:=coneFrame T p x
  obtain ⟨ort,_,_⟩:=cone_frame_orthogonal T p x hr hv
  obtain ⟨gg,rad,_⟩:=canonical_gram_coordinates T p x hr hv
  have law:=orthogonal_gram_data (T:=T x) sym vol ort
  have gt : G.trace=L:=(OrbitPair.trace_orthogonal B _ ort).trans tr
  have gi : G.adjugate.trace=K:=by
    change (BlockStress.conjugate B (T x)).adjugate.trace=K
    rw [BlockStress.adjugate_conj B _ ort];exact (OrbitPair.trace_orthogonal B _ ort).trans inv
  have w:=canonical_angular_readings T p x hr hv
  dsimp only at w
  rw [gg] at w
  obtain ⟨g10,g20,_,g12,g11⟩:=rank_adapted_entries G u (v x) L K law.1 law.2 gt gi rad good.1 hv.ne' w.1 w.2
  obtain ⟨sq,a,b⟩:=canonical_cramer_equations T p x L K (2*L) (2*K) hr hv reg good sym vol tr inv sys
  have sl:=affine_cramer_values L K u ((v x)^2) good.1 good.2.1.ne' good.2.2.1 good.2.2.2
  change along _ v x=rankSlopes L K u _ _ _ 0 at a
  change along _ v x=materialSphereShear T p x*rankSlopes L K u _ _ _ 1 at b
  rw [sl] at a b
  change along _ v x=2*L-4*u-2*u*transverseShape L K u ((v x)^2) at a
  change along _ v x=signedAngularShear G*(2*u) at b
  have ns : signedAngularShear G≠0:=by
    intro e;apply good.2.2.1
    change signedAngularShear G^2=_ at sq
    rw [←sq,e];norm_num
  exact ⟨by rw [a,g11];ring,by rw [b,g12];ring,g12 ▸ mul_ne_zero good.1 ns,g10,g20,gt,rad⟩

end
end Ericksen.Plane.Dilation
