import Ericksen.ZeroTwistFibre
import Ericksen.NormalizedStates
import Ericksen.AngularCircleBound

namespace Ericksen.Plane
noncomputable section
open Set Frame Local Compatibility MvPolynomial

private theorem real_base_row (d : V) (x : Vec 17) (br : brackets x=0) (j : Fin 45) :
    sliceReading d x [] j=centralResidual d (secondBlock x) j := by
  change aeval x (thirdDebt d (geometricRhs d) (thirdComplement j))=_
  rw [fibre_debt_correct]
  have h : (x ∘ into17) ∘ into15=0 := br
  simp only [fibreDebt,centralResidual,funext (fibre_k_central d x h)]
  rfl

/-- All nine original G.S1 identities packaged in the historical real
interface, without prescribing the rows or requiring a realization. -/
theorem actual_bracket_slice_rows (d : V) (spec : Spectrum d) : BracketSliceRows d := by
  constructor
  · intro x br
    dsimp only
    simp only [real_base_row d x br]
    let q:=secondBlock x
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination real_central_row_0 d spec q
    · linear_combination real_central_row_11 d spec q
    · linear_combination real_central_row_8 d spec q
    · linear_combination real_central_row_14 d spec q
  · intro x br h1 h2 h4
    dsimp only
    simp only [real_base_row d x br]
    exact ⟨real_central_row_33 d spec _ h1 h2 h4,real_central_row_37 d spec _ h1 h2 h4,real_central_row_44 d spec _ h1 h2 h4⟩
  · intro x br hq
    let t:=thirdBlock x
    have point : x=tauPoint t := by
      funext k; induction k using @Fin.addCases 15 2 with
      | right k => simp [tauPoint,t,thirdBlock,tIndex]
      | left k => induction k using @Fin.addCases 9 6 with
        | left k => simpa [tauPoint,brackets,into17,into15] using congrFun br k
        | right k => simpa [tauPoint,secondBlock,into17,qIndex] using congrFun hq k
    obtain ⟨h,g⟩:=terminal_word_polynomials d spec
    change (ratio d+1)*sliceReading d x [1,1] 14=24*t 0^2 ∧ sliceReading d x [2,2] 22=6*ratio d*t 1^2
    rw [point]; constructor
    · simpa only [map_add,map_mul,map_ofNat,map_one,map_pow,aeval_X,aeval_C,tau_word_eval] using congrArg (aeval t) h
    · simpa only [map_add,map_mul,map_ofNat,map_one,map_pow,aeval_X,aeval_C,tau_word_eval] using congrArg (aeval t) g

/-- The real G.S1 isolation input to the compactness and continuation
theorems follows from the three spectral units and three gaps. -/
theorem fixed_spectrum_isolated_brackets (d : V) (spec : Spectrum d) : IsolatedBrackets d :=
  isolated_of_slice_rows d spec (actual_bracket_slice_rows d spec)

/-- The real points of the actual ideal inherit all real weighted dilations. -/
theorem real_compatible_dilation (d : V) {x : Vec 17} (hx : x∈realStates d) (a : ℝ) :
    dilation a x∈realStates d := by
  have scaled:=ambient_compatible_scale d (x:=fun j => (x j:ℂ)) hx (a:ℂ)
  have eq : (fun j => ((dilation a x j:ℝ):ℂ))=scaleState (a:ℂ) (fun j => (x j:ℂ)) := by
    funext j; simp [dilation,scaleState]
  change (fun j => ((dilation a x j:ℝ):ℂ))∈zeroLocus (paperIdeal d)
  rwa [eq]

/-- Every normalized state-and-kernel pair in Lemma I.2 lies in this
compact set, including pairs over singular states. Only Spectrum is required. -/
theorem fixed_spectrum_compact_state_kernel (d : V) (spec : Spectrum d) :
    IsCompact {z : Vec 17 × Vec 4 | z.1∈realStates d ∧ squareSum (brackets z.1)=1 ∧
      squareSum (fun i : Fin 3 => z.2 i.castSucc)=1 ∧ |z.2 3|≤1 ∧ motionColumns d z.1 z.2=0} :=
  compact_full_state_kernel d (fixed_spectrum_isolated_brackets d spec)
    (fun _ h a _ => real_compatible_dilation d h a)

/-- For a positive simple spectrum a single bracket bound works for all
coherent circle readings of the prescribed circle geometry. -/
theorem fixed_spectrum_closed_circle_bound (d : V) (pos : ∀ i,0<d i)
    (inj : Function.Injective d) (c : CircleGeometry) :
    ∃ M : ℝ,0<M ∧ ∀ a : CircleReadings d c,∀ x,a.bracket x<M := by
  have spec : Spectrum d := ⟨(pos 0).ne',(pos 1).ne',(pos 2).ne',
    sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide)),sub_ne_zero.mpr (inj.ne (by decide))⟩
  exact angular_closed_circle_bound d (fixed_spectrum_isolated_brackets d spec) pos inj c

end
end Ericksen.Plane
