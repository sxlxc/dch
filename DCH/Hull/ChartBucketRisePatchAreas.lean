module

public import DCH.Hull.ChartBucketRisePatchBuildFork
import all DCH.Parametric.NavigationTraversal
import Mathlib.Tactic

/-! Each pending navigation result owns a separate finite set of records. The child endpoint source is kept distinct from these sets. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationTraversal
open PointerMachine BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept)
open PageCollectMachine (items)
open NavigationBuildMachine (Wrapped Bounds)
open QueryPageMachine (directory)
open FingerTree.ReadCode.Block (Heap)
open scoped Classical


open DCH.Primal.Physical.ChartIndex.Buckets.PairPage (identical)
open DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch (BuiltPage join_new terminal_new)
open PageSeekMachine (kept_keys)
variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
  {base h k : Heap 4} {w v : Word} {A B old : Finset ℕ}
  {ts ts' : List (Option (RecordKeys.Page α))} {vs vs' : List (RecordKeys.Page α)}


inductive Areas (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (base h : Heap 4) :
    Word → List (RecordKeys.Page α) → Finset ℕ → Prop
  | nil : Areas addr slot fb tag base h .nil [] ∅
  | cons {i a p w ps A B}
      (row_ : h.lookup i=some (stackRow (.ptr a) w))
      (pushed : BuiltPage addr slot fb tag base h p a A)
      (tail : Areas addr slot fb tag base h w ps B)
      (off : Disjoint A B) :
      Areas addr slot fb tag base h (.ptr i) (p::ps) (A∪B)

theorem Areas.mono (st : Areas addr slot fb tag base h v vs A) (keep : Kept h k) :
    Areas addr slot fb tag base k v vs A := by
  induction st with
  | nil => exact .nil
  | cons read built _ off ih => exact .cons (keep _ _ read) (built.mono keep) ih off

theorem Areas.live (st : Areas addr slot fb tag base h v vs A) : A⊆h.keys := by
  induction st with
  | nil => exact Finset.empty_subset _
  | cons _ built _ _ ih => exact Finset.union_subset built.live ih

theorem Areas.results (st : Areas addr slot fb tag base h v vs A) (keep : Kept base h) :
    Results addr slot fb tag h v vs := by
  induction st with
  | nil => exact .nil
  | cons read built _ _ ih => exact .cons read (built.wrapped keep) ih

def Supplies (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (base : Heap 4)
    (ts : List (Option (RecordKeys.Page α))) :=
  ∀p,some p∈ts → ∀e∈items p,NavigationBuildMachine.Bounds addr slot fb tag base e

theorem Supplies.next (s : Supplies addr slot fb tag base ts) (move : Move ts vs ts' vs') :
    Supplies addr slot fb tag base ts' := by
  cases move with
  | leaf | join => exact fun p hp => s p (List.mem_cons_of_mem _ hp)
  | fork l r tasks =>
    intro p hp
    simp only [List.mem_cons,Option.some.injEq,reduceCtorEq,false_or] at hp
    rcases hp with rfl|rfl|hit
    · exact fun e he => s (.link p r) List.mem_cons_self _ (List.mem_append_left _ he)
    · exact fun e he => s (.link l p) List.mem_cons_self _ (List.mem_append_right _ he)
    · exact s _ (List.mem_cons_of_mem _ hit)

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationTraversal
