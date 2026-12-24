module

public import DCH.JoinDelete.PacketCopy
public import DCH.JoinDelete.JoinFork
public import DCH.Merger.Machine.ExclusiveRemoval
public import DCH.Merger.Machine.PendingSource
public import DCH.Merger.Machine.IndexTable
import Mathlib.Tactic

/-! Forward-only copying of an arbitrary child packet into fresh source occurrences. The caller may keep every original shell and base. The public locator and directory stay in registers zero and nine. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical


def blocks (b : Fin 6) : Block (Fin 6) := match b.val with
  | 0 => ⟨[.clear 3],.equal 1 3 5 1⟩
  | 1 => ⟨[.read 1 0 6,.read 1 1 1,.allocate 4,.put ⟨4,0,6⟩,.copy 4 2],.go 2⟩
  | 2 => ⟨[],.equal 1 3 4 3⟩
  | 3 => ⟨[.read 1 0 6,.read 1 1 1,.allocate 5,.put ⟨5,0,6⟩,.put ⟨4,1,5⟩,.copy 5 4],.go 2⟩
  | 4 => ⟨[.copy 2 1],.go 5⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 6) (m : Memory) := state blocks (entry blocks b) m
def clone : Routine 10 9 := ⟨_,entry blocks 0,instruction blocks⟩
def row (a : ℕ) := Function.update (fun _ : Fin 9 => Word.nil) 0 (.ptr a)
def linked (a i : ℕ) := Function.update (row a) 1 (.ptr i)
def replica (i : ℕ) (c : Cell) : Cell := ⟨i,c.base,c.point⟩

variable {h k u : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m : Memory}

theorem append_allocated {is js : List ℕ} (base : Allocated h k is) (next : Allocated k u js) :
    Allocated h u (js++is) := by
  induction next with
  | nil => exact base
  | push _ i r fresh ih => exact ih.push i r fresh

theorem new_cells {is : List ℕ} (new_ : Allocated h k is) : ∀i∈is,i∉h.keys := by
  induction new_ with
  | nil => simp
  | push base i r fresh ih =>
    intro j mem
    rcases List.mem_cons.mp mem with rfl|rest
    · rintro live
      obtain ⟨record,at_⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
      exact fresh (Finmap.mem_of_lookup_eq_some (base.lookup at_))
    · exact ih _ rest

def advance (m : Memory) (x : Cell) (tail : List Cell) (heap : Storage) : Memory :=
  ⟨Function.update (Function.update (Function.update (Function.update m.regs 6 (.ptr x.base))
    1 (head tail)) 5 (.ptr m.fresh)) 4 (.ptr m.fresh),heap⟩

private theorem swap {a b : Fin 9 → Word} {i j : ℕ} (diff : i≠j) :
    (h.insert i a).insert j b=(h.insert j b).insert i a := by
  apply Finmap.ext_lookup
  intro t
  by_cases x : t=i
  · subst t
    simp [Finmap.lookup_insert_of_ne _ diff]
  by_cases y : t=j
  · subst t
    simp [Finmap.lookup_insert_of_ne _ diff.symm]
  rw [Finmap.lookup_insert_of_ne _ y,Finmap.lookup_insert_of_ne _ x,
    Finmap.lookup_insert_of_ne _ x,Finmap.lookup_insert_of_ne _ y]

theorem advance_exec (tail : Chain h 1 (x::xs)) (free : i∉h.keys)
    (present : m.heap=h.insert i (row c.base))
    (cur : m.regs 1=.ptr x.addr) (prev : m.regs 4=.ptr i) :
    let heap := (h.insert i (linked c.base m.fresh)).insert m.fresh (row x.base)
    Trace (machine blocks) (At 3 m) (At 2 (advance m x xs heap)) 7 (m.heap.keys.card+1) := by
  obtain ⟨r,live,base,link,_,_⟩ := tail
  have lk : m.heap.lookup x.addr=some r := by rw [present];exact Extends.insert _ _ _ free _ _ live
  have old : m.heap.lookup i=some (row c.base) := by rw [present,Finmap.lookup_insert]
  have diff : i≠m.fresh := fun e => m.fresh_absent (e ▸ Finmap.mem_of_lookup_eq_some old)
  have eq : (m.heap.insert m.fresh (row x.base)).insert i (linked c.base m.fresh)=
      (h.insert i (linked c.base m.fresh)).insert m.fresh (row x.base) := by
    rw [swap diff.symm,present,Finmap.insert_insert]
  let heap := (h.insert i (linked c.base m.fresh)).insert m.fresh (row x.base)
  have body := block blocks (b:=3) (dst:=2) (m:=m) (n:=advance m x xs heap)
    (by
      simp only [Memory.fresh,linked,row] at diff eq old
      simp [blocks,runOps,Op.apply,change,cur,prev,lk,base,link,Function.update,
        Finmap.insert_insert,advance,heap,Finmap.lookup_insert_of_ne,diff,old,row,linked,Memory.fresh]
      exact eq) rfl
  simpa [blocks,Op.allocations] using body

end DCH.JoinDelete.Physical.ForkPath.Borrowed
