module

public import DCH.Hull.ChartSlotSoloAccounting
public import DCH.JoinDelete.ForkPublish
public import DCH.Hull.ChartSlotGroveIndexScratch
public import DCH.Hull.ChartSlotSoloPatch
import Mathlib.Tactic

/-! The count correction preserves scratch word seven at this same level header. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Patch
open JoinDelete.Physical
open Merger.Physical Merger.Physical.SourceSplice
variable {node : ℕ} {pre post xs : List Cell} {s t : ExtractorMove.Local}

theorem scratch {cost peak : ℕ} (issued : program.Runs s t cost peak) (tree : Thread s.heap node (pre++x::post))
    (size : FingerTree.Code.read s.heap node 2=some (.scalar ((pre++x::post).length : ℕ)))
    (chain : Merger.Physical.Chain s.heap 1 xs)
    (valid : ∀c∈xs,∃a,FingerTree.Code.read s.heap c.addr 3=some (.ptr a))
    (apart : (xs.map Cell.addr).Disjoint (node::(pre++x::post).map Cell.addr))
    (slot : s.reg 0=.ptr x.addr) (head_ : s.reg 1=head xs) (root : s.reg 9=.ptr node) :
    FingerTree.Code.read t.heap node 7=FingerTree.Code.read s.heap node 7 := by
  have refs (i : ℕ) : ∃a,i∈xs.map Cell.addr → FingerTree.Code.read s.heap i 3=some (.ptr a) := by
    by_cases hi : i∈xs.map Cell.addr
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
      obtain ⟨a,eq⟩ := valid c hc
      exact ⟨a,fun _ => eq⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose loc handles using refs
  obtain ⟨u,splice,keys,linked,first,stop,ret,top,pred,_,links_,fields,elsewhere⟩ :=
    SlotSplice.program_runs s node pre post xs x loc tree chain handles apart slot head_ root
  have links : Links u.heap 1 (xs.map Cell.addr) (ptr (headAddr post)) := by
    have all_ : Links u.heap 1 ((node::pre.map Cell.addr)++(xs.map Cell.addr++post.map Cell.addr)) .nil :=
      by simpa using linked.forward
    simpa only [lastWord_head] using ((links_append ..).mp ((links_append ..).mp all_).2).1
  have rhs (i : ℕ) (hi : i∈xs.map Cell.addr) : Word.ptr i≠ptr (headAddr post) := by
    cases eq : headAddr post with
    | none => simp [ptr]
    | some a =>
      intro same
      have where_ : i=a := Word.ptr.inj (by simpa [ptr] using same)
      subst a
      apply apart hi
      rw [List.map_append,List.map_cons]
      exact .tail _ (List.mem_append_right _ (.tail _ (headAddr_mem eq)))
  have counter : FingerTree.Code.read u.heap node 2=some (.scalar (pre.length+post.length+1 : ℕ)) := by
    rw [fields _ _ (by decide) (by decide) (by decide) (.inr (by decide)),size]
    simp [Nat.add_assoc]
  obtain ⟨t,run,heap,start_,guard_,back,node_⟩ := HullCount.fixCount_runs u (xs.map Cell.addr)
    (ptr (headAddr post)) node (pre.length+post.length) counter links rhs
    (by rw [first,nextAt_head]) stop top
  obtain ⟨row,lk,_⟩ := FingerTree.Code.fetch counter
  have edit : Preserves u.heap t.heap 2 := by rw [heap,setField,lk];exact Preserves.edit lk ..
  have total := Routine.seq_runs 0 splice run
  have exit_ := SlotSplice.Scratch.same issued total
  rw [exit_]
  exact (edit.2 _ 7 (by decide)).trans
    (SlotSplice.Scratch.kept splice node pre post xs x loc tree chain handles apart slot head_ root)

end Patch

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
