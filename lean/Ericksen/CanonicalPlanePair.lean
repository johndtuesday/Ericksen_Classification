import Ericksen.CanonicalCylinderPair

namespace Ericksen.OrbitPair
noncomputable section
open Set Filter Topology Matrix Local Cartesian Phase Frame Compatibility Tilt
open scoped ContDiff

/-- Constant Cartesian partials on a ball give an affine scalar reading
with the stated transverse slope. -/
theorem planar_column_primitive (F : V → ℝ) (o : V) (P : ℝ)
    (reg : ∀ᶠ x in 𝓝 o,DifferentiableAt ℝ F x ∧ partialD 0 F x=P ∧ partialD 1 F x=0 ∧ partialD 2 F x=0) :
    ∃ b : ℝ,F =ᶠ[𝓝 o] fun x => P*x 0+b := by
  let A : V →L[ℝ] ℝ := P • ContinuousLinearMap.proj 0
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp reg
  have eq (x) (hx : x∈Metric.ball o r) : fderiv ℝ F x=fderiv ℝ A x := by
    rw [A.hasFDerivAt.fderiv]; ext w
    rw [← basis_sum w,map_sum,map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul,map_smul]
    congr 1
    change partialD i F x=P*(basisVector i 0)
    obtain ⟨_,p,q,s⟩ := h hx
    fin_cases i <;> simp [basisVector,p,q,s]
  obtain ⟨b,hb⟩ := Metric.isOpen_ball.exists_eq_add_of_fderiv_eq (convex_ball o r).isPreconnected
    (fun x hx => (h hx).1.differentiableWithinAt) A.differentiable.differentiableOn eq
  exact ⟨b,Filter.mem_of_superset (Metric.ball_mem_nhds o hr) hb⟩

/-- Two Cartesian source translations force a positive affine placement when
the second target motion is any matching Euclidean Killing generator.
The axial target translation and fixed material spectrum are as in H.S3. -/
theorem canonical_plane_affine (c : Chart) (inc : incompressible c) (L S : ℝ)
    (spec : fixedReadings c L S)
    (h : Generator 0) (v : V) (nv : v≠0)
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (pair : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 1)=h.field (placed c x)) :
    affinePositive c := by
  let o := c.base.coords; let f := placed c; let C := pullMetric f
  let T := constantTranslation (basisVector 1); let Z := constantTranslation (basisVector 2)
  have sf (x) (hx : x∈c.source) : ContDiffAt ℝ 2 f x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have t : ∀ᶠ x in 𝓝 o,fderiv ℝ f x (T.field x)=h.field (f x) := by simpa [T,constantTranslation_field] using pair
  have z : ∀ᶠ x in 𝓝 o,fderiv ℝ f x (Z.field x)=(constantTranslation v).field (f x) := by
    simpa [Z,constantTranslation_field] using ax
  have dg (a : Generator 0) (x : V) : HasFDerivAt a.field a.rotation x := by
    simpa [Generator.field] using a.rotation.hasFDerivAt.add_const a.translation
  have comm := pushforward_axial_derivative f T.field h.field (sf _ c.hasBase) (dg _ _).differentiableAt
    (dg _ _).differentiableAt (t.mono fun _ e => e.symm) ax (by rw [(dg _ _).fderiv]; rfl)
  rw [(dg _ _).fderiv] at comm
  have aligned : T.spin=T.spin 2 • basisVector 2 := by simp [T,constantTranslation,Generator.spin]
  obtain ⟨s,a,m,_,block⟩ := orbit_gram_affine c inc.1 T h v nv aligned comm ax t
  obtain ⟨P,fp⟩ := matched_force c inc T h t
  obtain ⟨Q,fq⟩ := matched_force c inc Z _ z
  have tang (i : Fin 3) (j : Generator 0)
      (push : ∀ᶠ x in 𝓝 o,fderiv ℝ f x ((constantTranslation (basisVector i)).field x)=j.field (f x)) :
      ∀ᶠ x in 𝓝 o,∀ a b,partialD i (fun y => C y a b) x=0 := by
    filter_upwards [eventually_eventually_nhds.mpr push,c.openSource.mem_nhds c.hasBase] with x px hx
    intro a b
    have eq := matched_reading f (constantTranslation (basisVector i)) j (sf x hx) px a b
    change fderiv ℝ (fun y => C y a b) x ((constantTranslation (basisVector i)).field x)=_ at eq
    rw [constantTranslation_field] at eq
    simpa [partialD,constantTranslation,derivativeMetric,dot] using eq
  have one := tang 1 h t; have two := tang 2 _ z
  have mixed (i : Fin 3) (p : ℝ) (pr : ∀ᶠ x in 𝓝 o,dot (divergence C x) ((constantTranslation (basisVector i)).field x)=p) :
      ∃ b : ℝ,(fun y => C y i 0) =ᶠ[𝓝 o] fun x => p*x 0+b := by
    apply planar_column_primitive
    filter_upwards [one,two,pr,c.openSource.mem_nhds c.hasBase] with x h1 h2 e hx
    have read : divergence C x i=p := by simpa [constantTranslation_field,dot,basisVector] using e
    change (∑ j : Fin 3,partialD j (fun y => C y i j) x)=p at read
    rw [Fin.sum_univ_three,h1,h2,add_zero,add_zero] at read
    exact ⟨pullMetric_diff f (sf x hx) i 0,read,h1 i 0,h2 i 0⟩
  obtain ⟨b,pb⟩ := mixed 1 P fp; obtain ⟨e,qe⟩ := mixed 2 Q fq
  let k := dot v v
  let B := symTensor (L-a-k) b e a m k
  let D := symTensor (-2*s) P Q (2*s) 0 0
  have all : ∀ᶠ x in 𝓝 o,(∀ i j,C x i j=B i j+D i j*x 0) ∧ squaredReading (C x)=S := by
    filter_upwards [block,pb,qe,spec,c.openSource.mem_nhds c.hasBase] with x bl hp hq mc hx
    have trc : C x 0 0+C x 1 1+C x 2 2=L := by simpa only [tr,Fin.sum_univ_three] using mc.1
    have sq : squaredReading (C x)=S := mc.2
    have ee : orbitArea T x=x 0 := by simp [orbitArea,T,Generator.spin,constantTranslation,basisVector]
    rw [ee] at bl
    have read (i j : Fin 3) : pulledMetric c ⟨x⟩ (basisVector i) (basisVector j)=C x j i := by
      rw [gram_reading c hx]; simp [C,f,dot,basisVector,mulVec,dotProduct]
    change pulledMetric c ⟨x⟩ ((constantTranslation (basisVector 1)).field x) _=_ ∧ _ at bl
    simp only [T,constantTranslation_field,read] at bl
    obtain ⟨aa,mm,kk⟩ := bl
    have sym (i j : Fin 3) : C x i j=C x j i := pullMetric_symmetric f x i j
    refine ⟨?_,sq⟩
    intro i j; fin_cases i <;> fin_cases j <;>
      simp [B,D,symTensor,sym 0 1,sym 0 2,sym 1 2,k] <;> linarith
  let ℓ := fun r : ℝ => ![r,o 1,o 2]
  have path : Tendsto ℓ (𝓝 (o 0)) (𝓝 o) := by
    have lc : Continuous ℓ := continuous_pi fun i => by fin_cases i <;> simp [ℓ] <;> fun_prop
    have same : ℓ (o 0)=o := by funext i; fin_cases i <;> rfl
    simpa only [same] using lc.continuousAt (x := o 0) |>.tendsto
  have scalar : ∀ᶠ r in 𝓝 (o 0),∑ i : Fin 3 × Fin 3,(B i.1 i.2 + D i.1 i.2*r)^2=S := by
    filter_upwards [path.eventually all] with r h
    simpa only [squaredReading,h.1,ℓ,Matrix.cons_val_zero] using h.2
  have zero := planar_slopes_vanish (fun i : Fin 3 × Fin 3 => B i.1 i.2) (fun i => D i.1 i.2) scalar
  apply affine_of_constant_gram c (M := B)
  filter_upwards [all] with x h
  ext i j
  have zz : D i j=0 := zero (i,j)
  change C x i j=B i j
  rw [h.1 i j,zz,zero_mul,add_zero]

end
end Ericksen.OrbitPair
