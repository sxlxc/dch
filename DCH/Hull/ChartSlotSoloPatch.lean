module

public import DCH.Hull.ChartSlotSoloAccounting
public import DCH.JoinDelete.ForkPublish
public import DCH.Hull.ChartSlotGroveIndexScratch
import Mathlib.Tactic

/-! Install the exact returned packet into the parent's counted thread. The two walks cost 19 and 5 instructions per output occurrence. They preserve the surviving locators and links to the child level. -/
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

def program : Routine 10 9 := .seq 0 SlotSplice.program HullCount.fixCount

structure Installed (H K : Rows 9) (node : ℕ) (pre post xs : List Cell) (v : Cell) : Prop where
  keys : K.keys=H.keys
  thread : Thread K node (pre++xs++post)
  count : FingerTree.Code.read K node 2=some (.scalar ((pre++xs++post).length : ℕ))
  saved : FingerTree.Code.read K v.addr 8=some (ptr (lastAddr pre))
  same : ∀i f,f≠1 → f≠8 → f≠7 → (i≠node ∨ f≠2) → (i∉xs.map Cell.addr ∨ f≠4) →
    FingerTree.Code.read K i f=FingerTree.Code.read H i f
  away : ∀i,i∉node::(pre++v::post).map Cell.addr → i∉xs.map Cell.addr → ∀f,
    FingerTree.Code.read K i f=FingerTree.Code.read H i f

  backup : FingerTree.Code.read K node 7=FingerTree.Code.read H node 7

theorem program_runs (tree : Thread s.heap node (pre++x::post))
    (size : FingerTree.Code.read s.heap node 2=some (.scalar ((pre++x::post).length : ℕ)))
    (chain : Merger.Physical.Chain s.heap 1 xs)
    (valid : ∀c∈xs,∃a,FingerTree.Code.read s.heap c.addr 3=some (.ptr a))
    (apart : (xs.map Cell.addr).Disjoint (node::(pre++x::post).map Cell.addr))
    (slot : s.reg 0=.ptr x.addr) (head_ : s.reg 1=head xs) (root : s.reg 9=.ptr node) :
    ∃t,program.Runs s t (24*xs.length+52) s.size ∧
      Installed s.heap t.heap node pre post xs x ∧
      t.reg 0=firstWord xs (headAddr post) ∧ t.reg 3=ptr (headAddr post) ∧
      t.reg 6=.ptr x.addr ∧ t.reg 9=.ptr node := by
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
  have bound := splice.output_size
  refine ⟨t,total.mono (by rw [List.length_map];omega) (by omega),
    ⟨edit.1.symm.trans keys,⟨linked.forward.copy (fun _ _ => edit.2 _ 1 (by decide)),
      linked.backward.copy (fun _ _ => edit.2 _ 8 (by decide)),linked.unique,
      edit.chain (by decide) (by decide) (by decide) linked.cells⟩,?_,
      (edit.2 _ _ (by decide)).trans pred,?_,?_,?_⟩,start_.trans first,guard_,back.trans ret,node_⟩
  · simp [heap,setField,lk,FingerTree.Code.read,Nat.add_assoc,Nat.add_comm]
  · intro i f front rear tmp count aux
    rw [heap,SharedHandle.read_set_other _ _ _ _ _ _ count]
    by_cases mem : i∈xs.map Cell.addr
    · by_cases eq : f=3
      · subst f; exact (links_ i mem).trans (handles i mem).symm
      exact fields i f front rear tmp (.inr ⟨eq,aux.resolve_left (not_not.mpr mem)⟩)
    exact fields i f front rear tmp (.inl mem)
  · intro i old fresh f
    have ne : i≠node := fun eq => old (List.mem_cons.mpr (.inl eq))
    rw [heap,SharedHandle.read_set_other _ _ _ _ _ _ (.inl ne)]
    exact elsewhere i old fresh f
  · exact (edit.2 _ 7 (by decide)).trans
      (SlotSplice.Scratch.kept splice node pre post xs x loc tree chain handles apart slot head_ root)

end Patch

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
