import Ericksen.AlgebraicRulerFlatness
import Ericksen.SingularRulerTransport

namespace Ericksen.Plane.Dilation
noncomputable section
open Local Frame Cartesian Compatibility Filter Set Topology
open scoped ContDiff

/-- First variation of the frame rate, allowing the nine bracket readings and
the three columns to move simultaneously. -/
def rulerRateVariation (w : V) (b db : Vec 9) (A dA : RulerColumns) (j : Fin 3) : RulerColumns :=
  fun k a=>∑ l,(gamma w db j k l*A l a+gamma w b j k l*dA l a)

private theorem frameRate_along {w : V} {b : ℝ → Vec 9} {A : ℝ → RulerColumns}
    {db dA t} (hb : HasDerivAt b db t) (hA : HasDerivAt A dA t) (j : Fin 3) :
    HasDerivAt (fun u=>frameRate w (b u) (A u) j) (rulerRateVariation w (b t) db (A t) dA j) t := by
  apply hasDerivAt_pi.mpr;intro k
  apply hasDerivAt_pi.mpr;intro a
  apply HasDerivAt.sum;intro l _
  have dg:=(connectionForm w j k l).hasFDerivAt.comp_hasDerivAt t hb
  have da:=hasDerivAt_pi.mp (hasDerivAt_pi.mp hA l) a
  simpa only [Function.comp_def,connectionForm_apply,add_comm,mul_comm] using dg.mul da

/-- Differentiating the two moving-column equations and antisymmetrizing gives
the structure-coefficient term plus the full curvature acting on the columns. -/
theorem ruler_variation_bracket (w : V) (b : Vec 9) (v : Vec 27) (A : RulerColumns) (i j k a : Fin 3) :
    let db:=fun i n=>v (idx i n)
    rulerRateVariation w b (db i) A (frameRate w b A i) j k a-
      rulerRateVariation w b (db j) A (frameRate w b A j) i k a =
      (∑ m,Frame.coeff b i j m*frameRate w b A m k a)+∑ l,curvature w b v i j k l*A l a := by
  simp only [rulerRateVariation,frameRate,curvature,Fin.sum_univ_three]
  ring

/-- In a first-order state variation the last component of the director field is
the material column. Its antisymmetrized derivative gives the signed torsion relation. -/
theorem frameRate_torsion (w : V) (unit : ∀ i,w i≠0) (b : Vec 9) (A : RulerColumns) (i j : Fin 3) :
    frameRate w b A i j-frameRate w b A j i=∑ l,Frame.coeff b i j l • A l := by
  funext a
  simp only [Pi.sub_apply,frameRate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro l _
  rw [←sub_mul,(reading_koszul_identities w unit b i j l).1]

/-- Complete derivative of one lifted principal field along an arbitrary curve
of state, spatial columns, material columns and placement. -/
theorem directorRate_along (d : V) {X : ℝ → RulerData} {W : RulerData} {t : ℝ} (h : HasDerivAt X W t) (j : Fin 3) :
    HasDerivAt (fun u=>directorRate d j (X u))
      (fderiv ℝ (determining d j) (X t).1 W.1,
       rulerRateVariation d (brackets (X t).1) (brackets W.1) (X t).2.1 W.2.1 j,
       rulerRateVariation (fun _=>1) (brackets (X t).1) (brackets W.1) (X t).2.2.1 W.2.2.1 j,
       W.2.2.1 j) t := by
  have hs:=h.fst
  have b:=bracketProjection.hasFDerivAt.comp_hasDerivAt t hs
  have ds:=((determining_smooth d j).differentiable (by simp) (X t).1).hasFDerivAt.comp_hasDerivAt t hs
  exact ds.prodMk ((frameRate_along b h.snd.fst j).prodMk
    ((frameRate_along b h.snd.snd.fst j).prodMk (hasDerivAt_pi.mp h.snd.snd.fst j)))

private theorem director_diff (d : V) (i : Fin 3) (X : RulerData) : DifferentiableAt ℝ (directorRate d i) X := by
  have cols (w : V) (A : RulerData → RulerColumns) (da : DifferentiableAt ℝ A X) :
      DifferentiableAt ℝ (fun z : RulerData=>frameRate w (brackets z.1) (A z) i) X := by
    apply differentiableAt_pi.mpr;intro j;apply differentiableAt_pi.mpr;intro a
    apply DifferentiableAt.sum (u:=Finset.univ);intro l _
    simpa only [Function.comp_apply,connectionForm_apply] using ((connectionForm w i j l).differentiableAt.comp _ (bracketProjection.differentiableAt.comp X differentiableAt_fst)).mul
      (differentiableAt_pi.mp (differentiableAt_pi.mp da l) a)
  have a : DifferentiableAt ℝ (fun z : RulerData=>z.2.1) X:=by fun_prop
  have b : DifferentiableAt ℝ (fun z : RulerData=>z.2.2.1) X:=by fun_prop
  exact (((determining_smooth d i).differentiable (by simp) _).comp X differentiableAt_fst).prodMk
    ((cols d _ a).prodMk ((cols _ _ b).prodMk (differentiableAt_pi.mp b i)))

/-- The ambient differential of a lifted field in a specified direction, with
all four blocks explicit. -/
theorem directorRate_differential (d : V) (j : Fin 3) (X W : RulerData) :
    DifferentiableAt ℝ (directorRate d j) X ∧ fderiv ℝ (directorRate d j) X W=
      (fderiv ℝ (determining d j) X.1 W.1,
       rulerRateVariation d (brackets X.1) (brackets W.1) X.2.1 W.2.1 j,
       rulerRateVariation (fun _=>1) (brackets X.1) (brackets W.1) X.2.2.1 W.2.2.1 j,W.2.2.1 j) := by
  have path : HasDerivAt (fun t : ℝ=>X+t • W) W 0:=by simpa using (((hasDerivAt_id (0:ℝ)).smul_const W).const_add X)
  have p:=directorRate_along d path j
  have diff:=director_diff d j X
  have m:=(show DifferentiableAt ℝ (directorRate d j) (X+(0:ℝ) • W) by simpa using diff).hasFDerivAt.comp_hasDerivAt 0 path
  exact ⟨diff,by simpa using m.unique p⟩

set_option maxHeartbeats 700000 in
/-- At every real compatible state the full lifted Lie bracket closes, including
both rotating rulers and the recentered placement. Arbitrary initial columns are allowed. -/
theorem lifted_director_bracket (d : V) (sp : Spectrum d) (X : RulerData) (real : X.1∈realStates d) (i j : Fin 3) :
    fderiv ℝ (directorRate d j) X (directorRate d i X)-fderiv ℝ (directorRate d i) X (directorRate d j X)=
      ∑ l,Frame.coeff (brackets X.1) i j l • directorRate d l X := by
  rw [(directorRate_differential ..).2,(directorRate_differential ..).2]
  have db (i : Fin 3) : brackets (directorRate d i X).1=fun n=>algebraicBracketJet d X.1 (idx i n):=by
    funext n;simp only [algebraicBracketJet,unpack_idx];rfl
  simp only [db]
  have col (w : V) (hw : w=(fun _=>1) ∨ w=d) (A : RulerColumns) (k a : Fin 3):=
    ruler_variation_bracket w (brackets X.1) (algebraicBracketJet d X.1) A i j k a
  apply Prod.ext
  · simpa only [Prod.fst_sub,Prod.fst_sum,Prod.smul_fst] using real_determining_bracket real i j
  apply Prod.ext
  · funext k a
    simpa only [Prod.snd_sub,Prod.fst_sub,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,
      Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,db,directorRate,
      algebraic_ruler_flatness d sp X.1 d (Or.inr rfl),zero_mul,Finset.sum_const_zero,add_zero] using col d (Or.inr rfl) X.2.1 k a
  apply Prod.ext
  · funext k a
    simpa only [Prod.snd_sub,Prod.fst_sub,Prod.snd_sum,Prod.fst_sum,Prod.smul_snd,Prod.smul_fst,
      Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,db,directorRate,
      algebraic_ruler_flatness d sp X.1 _ (Or.inl rfl),zero_mul,Finset.sum_const_zero,add_zero] using col _ (Or.inl rfl) X.2.2.1 k a
  · simpa only [Prod.snd_sub,Prod.snd_sum,Prod.smul_snd] using frameRate_torsion _ (fun _=>one_ne_zero) (brackets X.1) X.2.2.1 i j

end
end Ericksen.Plane.Dilation
