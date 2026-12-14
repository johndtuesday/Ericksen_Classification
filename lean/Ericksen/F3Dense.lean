import Ericksen.LocalExtension
import Ericksen.ListedAffine
import Ericksen.F3Equilibrium

namespace Ericksen.Local
noncomputable section
open Set Filter Topology Matrix

/-- For an arbitrary existing F3 listing, the base may be absent from the
parameter image. All its regular points have Cartesian pressure germs. -/
theorem F3.dense_of_listed (c : Chart) (A C k δ a b : ℝ) (volume : A*(k*b-δ*a)=1)
    (w : listedFamily c (.cylinderCylinder A C k δ a b volume)) : denseRegularEquilibrium c := by
  obtain ⟨g,h,N,T,hN,hbase,hsource,_,hT,_,hreg,_,hsub,hdense,agree⟩ := w
  let src := g.act ∘ F3.source
  refine ⟨N,src '' T,hN,hbase,hsource,?_,hsub,hdense,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨q,hq,rfl⟩
    have reg : 0 < q 0 ∧ 0 < A*(q 0)^2+C := hreg q hq
    have mp : map src (𝓝 q) = 𝓝 (src q) := by
      unfold src
      rw [← Filter.map_map, F3.source_map_nhds _ reg.1, g.map_act]
      rfl
    rw [← mp]
    exact image_mem_map (hT.mem_nhds hq)
  · rintro x ⟨q,hq,rfl⟩ hsrc
    apply F3.incompressible_of_regular_chart (c.rebase _ hsrc) g h A C k δ a b volume q rfl (hreg q hq)
    exact Filter.mem_of_superset (hT.mem_nhds hq) (fun t ht => agree t ht)

/-- Full sufficiency for Family.cylinderCylinder in the existing listing model. -/
theorem incompressible_of_listed_F3 (c : Chart) (A C k δ a b : ℝ) (vol : A*(k*b-δ*a)=1)
    (h : listedFamily c (.cylinderCylinder A C k δ a b vol)) : incompressible c :=
  incompressible_of_denseRegularEquilibrium c (F3.dense_of_listed c A C k δ a b vol h)

end
end Ericksen.Local
