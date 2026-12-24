module

public import DCH.Merger.Machine.ScanPivotJoinAccount
public import DCH.Merger.Machine.ReplaceSymbolicPublic
import Mathlib.Tactic

/-! Meter the same concrete activation and tagged-search path, including the intermediate raw state when a point shared by the two input lists needs a priority demotion. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Symbolic Filter
open Specialized (Setting)

/-- Both measurements have the same raw invocation and result, before applying
the priority adapter. In particular, a two-strike update cannot mix two different
intermediate states in its two accounts. -/
def sumMeter (M N : Augment.Meter) : Augment.Meter where
  rate := M.rate+N.rate
  extra s w := M.extra s w + N.extra s w
  charged s w d id L r k :=
    ∃i j,M.charged s w d id L r i ∧ N.charged s w d id L r j ∧ k=i+j
  calls A := by
    filter_upwards [M.calls A,N.calls A] with s first second
    intro I Y H K d p L w loc raw U B sub aft eq gone legal dom dom' rep run
    obtain ⟨⟨i,a⟩,hi⟩ := first I Y H K d p L w loc raw sub aft eq gone legal dom dom' rep run
    obtain ⟨⟨j,b⟩,hj⟩ := second I Y H K d p L w loc raw sub aft eq gone legal dom dom' rep run
    refine ⟨⟨_,i,j,a,b,rfl⟩,?_⟩
    rintro _ ⟨u,v,first_,second_,rfl⟩
    have := hi u first_
    have := hj v second_
    simp only [Nat.add_mul]
    omega

def both := sumMeter activation Online.Search.augmentation

def meter : Uniform.Meter where
  rate := max (startup+Online.Search.initialRate) (both.rate*3)
  extra s v := both.extra s v.core.raw
  added := both.Added
  cap s v := by
    apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left ..))
    rw [Nat.add_mul]
    exact Nat.add_le_add (cap s v) (Online.Search.cap s v)
  calls I d p L ok legal := by
    filter_upwards [both.added_spec I d p L ok legal] with s bound v name ans sub sub' rep run
    obtain ⟨total,cost⟩ := bound v name ans sub sub' rep run
    exact ⟨total,fun k pay => (cost k pay).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right ..)) _)⟩

theorem specification :
    Merger.Spec (Uniform.ops meter) Rep (Uniform.potential meter) (Uniform.rate meter) :=
  Uniform.spec meter

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
local notation "J" => I.replace d p L

theorem replace {v : State Online.scale} {loc : LocatorTable}
    (represented : Rep v I loc) (legal : LegalReplace I d p L) :
    ∃out,(Uniform.ops meter).replace v d (loc.locate p) L out ∧
    ∃next,Rep out.state (J) next ∧
      out.output=(I.report (J)).map next.locate ∧
      out.output.map ((Uniform.ops meter).read out.state)=(I.report (J)).map some ∧
      (∀q∈I.visible,q∈(J).visible → next.locate q=loc.locate q) ∧
      out.time+Uniform.potential meter out.state≤
        Uniform.potential meter v+Uniform.rate meter*(1+L.length+(I.report (J)).length) ∧
      out.peak≤Uniform.rate meter*(1+I.left.length+I.right.length+L.length) ∧
      (Uniform.ops meter).space out.state≤Uniform.rate meter*(1+(J).left.length+(J).right.length) :=
  Uniform.replace meter represented legal

end DCH.Merger.Physical.PaperReplace.Direct.Junction
