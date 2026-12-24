module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventRelink
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (repeatWhileNeq whileNeq_step whileNeq_done)
namespace Emit
variable {s : Splitter.Mem} {e : Event} {xs ys : List Event}
variable {phy : Heap} {pool : Finset Point} {es : Entries}
local notation "SeqAt" => DisjointCoreBack.LocalSearch.Stream

theorem relink_valid {base : Heap} (h : Valid base pool es e) :
    Valid base pool es (relink e ys) :=
  ⟨h.search,h.start,h.divider,h.ul,h.uh,h.vl,h.vh⟩

def relink_clip (h : Clipped phy e) : Clipped phy (relink e ys) :=
  ⟨h.z,h.live,h.left,h.right,h.chains⟩

def unique (xs ys : List Event) := (xs.map Event.slot ++ ys.map Event.slot).Nodup

theorem turn_stream (cur : s.reg 0 = .ptr e.slot) (zero : s.reg 10 = .nil)
    (acc : s.reg 3 = headE ys) (src : SeqAt s.heap phy pool es (e::xs))
    (dst : SeqAt s.heap phy pool es ys) (nd : unique (e::xs) ys) :
    ∃ t, (turn.toRoutine 27).Runs s t 14 s.size ∧ t.reg 0 = headE xs ∧
      t.reg 3 = headE (push e ys) ∧ t.reg 10 = .nil ∧
      SeqAt t.heap phy pool es xs ∧ SeqAt t.heap phy pool es (push e ys) ∧
      unique xs (push e ys) ∧ t.size + 1 + ys.length = s.size + (push e ys).length ∧
      ∀ i, i ≠ e.slot → t.heap.lookup i = s.heap.lookup i := by
  obtain ⟨row,link,⟨base,val⟩,⟨clip⟩,off,rest⟩ := src
  obtain ⟨t,go,pos,out,nul,change_⟩ := turn_runs cur zero acc row (live dst)
  have frame (i) (d : i ≠ e.slot) : t.heap.lookup i = s.heap.lookup i := by
    rcases change_ with ⟨_,h⟩|⟨_,h⟩
    · rw [h,Finmap.lookup_insert_of_ne _ d]
    rw [h,Finmap.lookup_erase_ne d]
  unfold unique at nd
  rw [List.map_cons,List.cons_append,List.nodup_cons,List.mem_append,not_or] at nd
  have x := rest.move (g:=t.heap) (fun i m => frame i fun eq => nd.1.1 (eq ▸ m))
  have y := dst.move (g:=t.heap) (fun i m => frame i fun eq => nd.1.2 (eq ▸ m))
  refine ⟨t,go,pos.trans link,out,nul,x,?_,?_,?_,frame⟩
  · rcases change_ with ⟨eq,h⟩|⟨eq,_⟩ <;> rw [eq]
    · exact ⟨by rw [h];exact Finmap.lookup_insert _,rfl,⟨base,relink_valid val⟩,
        ⟨relink_clip clip⟩,off,y⟩
    exact y
  · rcases change_ with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq]
    · have perm : (xs.map Event.slot ++ e.slot :: ys.map Event.slot).Perm
          (e.slot :: (xs.map Event.slot ++ ys.map Event.slot)) := List.perm_middle
      exact perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp [nd.1.1,nd.1.2],nd.2⟩)
    exact nd.2
  have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some row)
  unfold Store.size
  rcases change_ with ⟨eq,h⟩|⟨eq,h⟩
  · rw [eq,h,DCH.Unified.JoinDelete.keys_insert_eq,Finset.insert_eq_of_mem m,List.length_cons]
    omega
  rw [eq,h,Finmap.keys_erase,Finset.card_erase_add_one m]

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
