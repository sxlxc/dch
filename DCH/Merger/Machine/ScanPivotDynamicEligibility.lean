module

public import DCH.Merger.Machine.ScanPivotJoinMixed
import Mathlib.Tactic

/-! Preserve the inner legal invocation on each tagged path, with no additional charge until a real trace consumes the two books. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Symbolic
open Specialized (Setting)
open Filter
open PaperReplace.Extended (Domain)
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Setting}
  {v : Concrete s} {id k : ℕ} {ans : CallResult (Concrete s)}
  {w z : Bordered.State s.inner} {r : CallResult (Bordered.State s.inner)}
  {xs : List (Augment.Invocation s)} {a : Augment.Invocation s}
local notation "J" => I.replace d p L

/-- The recorded public strike carries its preconditions, including its exact
old inputs and the public name that led to the selected handle. -/
def Fits (s : Setting) (w : Bordered.State s.inner) (d : Bool) (id : ℕ) (L : List Point) :=
  ∃(I : Inputs) (loc : LocatorTable) (p : Point),
    Bordered.rep w I loc ∧ Domain s.code.domain I ∧ LegalReplace I d p L ∧
    Domain s.code.domain (I.replace d p L) ∧ loc.locate p=id

def evidence : Augment.Meter where
  rate := 0
  extra _ _ := 0
  charged s w d id L _ k := Fits s w d id L ∧ k=0
  calls _ := by
    filter_upwards with s
    intro I Y H K d p L w loc raw U B _ _ eq _ legal dom dom' rep _
    rw [←eq] at dom'
    exact ⟨⟨0,⟨U,loc,p,rep,dom,legal,dom',rfl⟩,rfl⟩,
      fun k h => by change Fits _ _ _ _ _ ∧ k=0 at h;simp [h.2]⟩

def tagged := sumMeter evidence Online.Search.augmentation

def meter : Uniform.Meter where
  rate := max Online.Search.initialRate (tagged.rate*3)
  extra s v := tagged.extra s v.core.raw
  added := tagged.Added
  cap s v := by
    change 0+Online.Search.augmentation.extra s v.core.raw≤_
    rw [zero_add]
    exact (Online.Search.cap s v).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  calls I d p L ok legal := by
    filter_upwards [tagged.added_spec I d p L ok legal] with s bound v name ans sub sub' rep run
    obtain ⟨total,cost⟩ := bound v name ans sub sub' rep run
    exact ⟨total,fun k pay => (cost k pay).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_right ..)) _)⟩

end Gaps.Books
end DCH.Merger.Physical.PaperReplace.Direct.Junction
