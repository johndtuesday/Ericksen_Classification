import Ericksen.KillingChord

namespace Ericksen.Tilt
noncomputable section
open Set Filter Topology Local Compatibility Cartesian Frame Phase
open scoped ContDiff

/-- The metric pulled back by a Cartesian derivative, on constant test vectors. -/
def derivativeMetric (f : V → V) (x u v : V) :=
  dot (fderiv ℝ f x u) (fderiv ℝ f x v)

private theorem developed_derivative (f K H : V → V) {x : V} (sf : ContDiffAt ℝ 2 f x)
    (dk : DifferentiableAt ℝ K x) (dh : DifferentiableAt ℝ H (f x))
    (law : H ∘ f =ᶠ[𝓝 x] fun q => fderiv ℝ f q (K q)) (u : V) :
    fderiv ℝ H (f x) (fderiv ℝ f x u) =
      fderiv ℝ f x (fderiv ℝ K x u) + fderiv ℝ (fderiv ℝ f) x (K x) u := by
  have df := sf.differentiableAt (by norm_num)
  have dj := (sf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have e := DFunLike.congr_fun (law.fderiv_eq (𝕜 := ℝ)) u
  have sym := sf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u (K x)
  simpa only [fderiv_comp x dh df,fderiv_clm_apply dj dk,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,sym] using e

/-- The two sides of the Killing equation under an actual pushforward. -/
theorem development_lie_reading (f K H : V → V) {x : V} (sf : ContDiffAt ℝ 2 f x)
    (dk : DifferentiableAt ℝ K x) (dh : DifferentiableAt ℝ H (f x))
    (law : H ∘ f =ᶠ[𝓝 x] fun q => fderiv ℝ f q (K q)) (u v : V) :
    dot (fderiv ℝ H (f x) (fderiv ℝ f x u)) (fderiv ℝ f x v) +
      dot (fderiv ℝ f x u) (fderiv ℝ H (f x) (fderiv ℝ f x v)) =
    along K (fun z => derivativeMetric f z u v) x +
      derivativeMetric f x (fderiv ℝ K x u) v + derivativeMetric f x u (fderiv ℝ K x v) := by
  let J := fderiv ℝ f
  have dj : DifferentiableAt ℝ J x := (sf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have col (w : V) : DifferentiableAt ℝ (fun z => J z w) x := dj.clm_apply (differentiableAt_const w)
  have dc (w : V) : Tilt.dir K (fun z => J z w) x = fderiv ℝ J x (K x) w := by
    have hd := dj.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    exact (DFunLike.congr_fun hd.fderiv (K x)).trans (by simp)
  have rd := dot_derivative K (fun z => J z u) (fun z => J z v) (col u) (col v)
  rw [dc,dc] at rd
  unfold derivativeMetric
  rw [developed_derivative f K H sf dk dh law u,developed_derivative f K H sf dk dh law v]
  change dotProduct (_+_) _ + dotProduct _ (_+_) = _
  simp only [add_dotProduct,dotProduct_add]
  change _ = along K (fun z => dot (J z u) (J z v)) x + _ + _
  rw [rd]; change _ = dotProduct _ _ + dotProduct _ _ + dotProduct _ _ + dotProduct _ _
  dsimp only [J]; ring

/-- A differentiable common infinitesimal isometry has skew derivative in
the target development, tested on arbitrary target vectors. -/
theorem pushforward_rate (f K H : V → V) {x : V} (sf : ContDiffAt ℝ 2 f x)
    (onto : Function.Surjective (fderiv ℝ f x)) (dk : DifferentiableAt ℝ K x)
    (dh : DifferentiableAt ℝ H (f x))
    (law : H ∘ f =ᶠ[𝓝 x] fun q => fderiv ℝ f q (K q))
    (pres : kills (derivativeMetric f) K x) : rate (fderiv ℝ H (f x)) 0 := by
  intro a b; obtain ⟨u,rfl⟩ := onto a; obtain ⟨v,rfl⟩ := onto b
  simpa only [mul_zero,zero_mul] using (development_lie_reading f K H sf dk dh law u v).trans (pres u v)

/-- A germ of matched translations transports the commutation equation
with a second field. Both axial derivatives vanish at the same point. -/
theorem pushforward_axial_derivative (f K H : V → V) {x u v : V} (sf : ContDiffAt ℝ 2 f x)
    (dk : DifferentiableAt ℝ K x) (dh : DifferentiableAt ℝ H (f x))
    (law : H ∘ f =ᶠ[𝓝 x] fun q => fderiv ℝ f q (K q))
    (trans : ∀ᶠ z in 𝓝 x,fderiv ℝ f z u=v) (comm : fderiv ℝ K x u=0) :
    fderiv ℝ H (f x) v=0 := by
  have dj := (sf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have eq : (fun z => fderiv ℝ f z u) =ᶠ[𝓝 x] fun _ => v := trans
  have e := DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (K x)
  have mixed : fderiv ℝ (fderiv ℝ f) x (K x) u=0 := by
    simpa [fderiv_clm_apply dj (differentiableAt_const u)] using e
  rw [← trans.self_of_nhds,developed_derivative f K H sf dk dh law u,comm,mixed,map_zero,zero_add]

private theorem read_metric (c : Chart) {x : V} (_hx : x∈c.source) (u v : V) :
    pulledMetric c ⟨x⟩ u v=derivativeMetric (placed c) x u v := by
  change dot ((jac (placed c) x).mulVec u) ((jac (placed c) x).mulVec v)=_
  rw [mat_action,mat_action]; rfl

/-- Two Cartesian skew affine generators coming from the actual field and its
pushforward. Their rotations annihilate the matched translation directions. -/
theorem paired_axial_generators (c : Chart) (K : V → V) (v : V)
    (ax : ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (basisVector 2)=v)
    (localLaw : ∀ᶠ x in 𝓝 c.base.coords,DifferentiableAt ℝ K x ∧ bracket axial K x=0 ∧
      rate (fderiv ℝ K x) 0 ∧ kills (fun y u w => pulledMetric c ⟨y⟩ u w) K x) :
    ∃ g h : Generator 0,K =ᶠ[𝓝 c.base.coords] g.field ∧ g.rotation (basisVector 2)=0 ∧
      h.rotation v=0 ∧ ∀ᶠ x in 𝓝 c.base.coords,fderiv ℝ (placed c) x (g.field x)=h.field (placed c x) := by
  let f := placed c; let l := inverseCoord c; let o := c.base.coords
  let H := (fun z => fderiv ℝ f z (K z)) ∘ l
  have sf (x) (hx : x∈c.source) : ContDiffAt ℝ 2 f x :=
    (c.smooth.contDiffAt (c.openSource.mem_nhds hx)).of_le (by decide)
  have sl (y) (hy : y∈c.target) : DifferentiableAt ℝ l y :=
    (c.smoothInverse.contDiffAt (c.openTarget.mem_nhds hy)).differentiableAt (by simp)
  have left (x) (hx : x∈c.source) : l (f x)=x := congrArg Material.coords (c.leftInv _ hx)
  have right (y) (hy : y∈c.target) : f (l y)=y := congrArg Current.coords (c.rightInv _ hy)
  have law (x) (hx : x∈c.source) : H ∘ f =ᶠ[𝓝 x] fun z => fderiv ℝ f z (K z) :=
    Filter.mem_of_superset (c.openSource.mem_nhds hx) fun z hz => by simp [H,Function.comp_def,left z hz]
  have onto (x) (hx : x∈c.source) : Function.Surjective (fderiv ℝ f x) := by
    have hy := c.mapsTo x hx
    have eq : f ∘ l =ᶠ[𝓝 (f x)] id := Filter.mem_of_superset (c.openTarget.mem_nhds hy) right
    have df : DifferentiableAt ℝ f (l (f x)) := by rw [left x hx]; exact (sf x hx).differentiableAt (by norm_num)
    have e := eq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp (f x) df (sl _ hy),left x hx,fderiv_id] at e
    intro w; exact ⟨_,DFunLike.congr_fun e w⟩
  have diff (x) (hx : x∈c.source) (dk : DifferentiableAt ℝ K x) : DifferentiableAt ℝ H (f x) := by
    apply DifferentiableAt.comp (f x) _ (sl _ (c.mapsTo x hx))
    rw [left x hx]
    exact ((sf x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl |>.clm_apply dk
  have read (x) (hx : x∈c.source) (k : kills (fun y u w => pulledMetric c ⟨y⟩ u w) K x) :
      kills (derivativeMetric f) K x := by
    intro u w; have e : (fun y => pulledMetric c ⟨y⟩ u w) =ᶠ[𝓝 x] fun y => derivativeMetric f y u w :=
      Filter.mem_of_superset (c.openSource.mem_nhds hx) fun _ hz => read_metric c hz u w
    simpa only [along,e.fderiv_eq,read_metric c hx] using k u w
  have co := c.hasBase; have fo := c.mapsTo o co
  have back : Tendsto l (𝓝 (f o)) (𝓝 o) := by
    have e : Tendsto l (𝓝 (f o)) (𝓝 (l (f o))) := (sl _ fo).continuousAt.tendsto
    simpa only [left o co] using e
  have regs : ∀ᶠ y in 𝓝 (f o),DifferentiableAt ℝ H y ∧ rate (fderiv ℝ H y) 0 := by
    filter_upwards [back.eventually localLaw,c.openTarget.mem_nhds fo] with y ly hy
    have hx := c.inverseMapsTo y hy
    have dh := diff (l y) hx ly.1
    have rate' := pushforward_rate f K H (sf _ hx) (onto _ hx) ly.1 dh (law _ hx) (read _ hx ly.2.2.2)
    change rate (fderiv ℝ H (f (l y))) 0 at rate'
    simpa only [right y hy] using And.intro dh rate'
  obtain ⟨h,hh,dh⟩ := generator_of_differentiable_killing H (f o) regs
  obtain ⟨g,hg,dg,_⟩ := axial_killing_generator K o (localLaw.mono fun x h => ⟨h.1,h.2.2.1⟩) localLaw.self_of_nhds.2.1
  have zero : fderiv ℝ K o (basisVector 2)=0 := by 
    have com := localLaw.self_of_nhds.2.1
    change fderiv ℝ K o (basisVector 2)-fderiv ℝ (fun _ : V => (basisVector 2 : V)) o (K o)=0 at com
    simpa using com
  refine ⟨g,h,hg,dg,dh ▸ pushforward_axial_derivative f K H (sf _ co) localLaw.self_of_nhds.1 regs.self_of_nhds.1 (law _ co) ax zero,?_⟩
  filter_upwards [hg,((sf o co).continuousAt.tendsto.eventually hh),law o co] with x kg kh lk
  exact (congrArg (fderiv ℝ f x) kg).symm.trans (lk.symm.trans kh)

end
end Ericksen.Tilt
