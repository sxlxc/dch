module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkMeaning
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Name)
open DCH.JoinDelete.Physical (Directory)
namespace Mark

variable {s : Bank} {I : Inputs} {x : Data} {d : Directory} {u : Name} {b : Bool}
  {h f : Heap} {vs : List Loc} {cs : List Cut} {ws : Writes}

theorem plan (m : Merged d I f s x u h) (own : ∀ c ∈ cs, Cuts.OnLane (x.lane b) c)
    (sym : cs.map Cut.symbolic = cutPlan I b) :
    ∃ ws, Trace false (x.lane b) cs ws := by
  have sub := Cuts.from_merge m b
  rw [← sym,List.flatMap_map] at sub
  have eq : (cs.flatMap ends).map Loc.point = cs.flatMap (fun a => Cuts.ends a.symbolic) := by
    clear sub own sym
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      exact congrArg (c.left.point :: c.right.point :: ·) ih
  rw [← eq] at sub
  apply trace (Cuts.unique m b) _ (by simp)
  rw [show pending false cs = cs.flatMap ends by cases cs <;> rfl]
  exact sub

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
