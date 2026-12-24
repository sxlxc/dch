module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Close
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete (rFree rFree_runs keys_erase_card_of_mem)

/-- Header-only retirement after transferring its tree and boundaries. -/
def releaseHeader : Machine := rFree (slot anchor)

theorem releaseHeader_runs {s : State} {z : SiteData} {p q l r w : Word}
    (cur : saved s anchor = .ptr z.addr)
    (lk : s.heap.lookup z.addr = some (siteRow z p q l r w)) :
    ∃ t, releaseHeader.Runs s t 1 s.size ∧ t.heap = s.heap.erase z.addr ∧
      t.size + 1 = s.size ∧ t.reg = s.reg := by
  have mem := Finmap.mem_of_lookup_eq_some lk
  refine ⟨_,rFree_runs s (slot anchor) cur mem,rfl,?_,rfl⟩
  exact keys_erase_card_of_mem (Finmap.mem_keys.mpr mem)

namespace Cleanup

def line : Destructor 29 := Fields.empty.chain 9
def endpoint : Destructor 30 := (Fields.child 2 line .empty).chain 9

/-- The retired list is linked through field 9. Each header owns both
endpoint descriptors and their optional lines. Trees have been transferred. -/
def retired : Destructor 31 := (Fields.child 2 endpoint (.child 3 endpoint .empty)).chain 9

def routine : Machine := embed retired.code

theorem routine_runs {s : State} {h frame : Heap}
    (part : Split s.heap h frame) (garbage : retired.owns (s.reg (port 0)) h) :
    ∃ t, routine.Runs s t (retired.rate*(1+h.keys.card)) s.size ∧
      t.heap = frame ∧ t.size + h.keys.card = s.size ∧ saved t = saved s := by
  obtain ⟨u,run,out⟩ := retired.sound (low s) garbage part.eq part.sep
  obtain ⟨t,go,eq,bank⟩ := embed_runs run
  have heap : t.heap = frame := (congrArg Store.heap eq).trans out
  refine ⟨t,go,heap,?_,bank⟩
  rw [Store.size,heap,Store.size,part.size,Nat.add_comm]

end Cleanup

end DCH.Unified.Merger.DisjointCoreTwoPhase
