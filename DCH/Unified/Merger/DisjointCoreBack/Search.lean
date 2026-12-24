module
public import DCH.Unified.Merger.DisjointCoreBack.LocalLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open GuardWindow GuardWindowBridge Schedule Queue
open DCH.Merger.Physical

/-- Each event has its own clipped geometric model. The two saved source
nodes carry the old links until the search bank returns. -/
structure SearchInput (s : Mem) (xs : List Event) (frame phy : Heap) where
  saved : Heap
  entries : Entries
  pool : Finset Point
  split : Split s.heap saved frame
  tape : Saved.Listing saved (s.reg 9) entries
  keys : saved.keys = (entries.map BridgeCode.Saved.row).toFinset
  unique : (entries.map BridgeCode.Saved.row).Nodup
  cap : entries.length ≤ 12
  stream : LocalSearch.Stream frame phy pool entries xs
  single : (xs.map Event.slot).Nodup
  sub : CertRefine.Seed.Contains phy frame
  start : s.reg 0 = headE xs
  nil : s.reg 8 = .nil

abbrev SearchWidth := 16 + Queue.R
def searchTickets := Routine.seq (Fin.castAdd Queue.R 8) LocalSearch.drain
  ((freeSpine 3 9 1 8).bank Queue.R)
def searchArgs (s : Mem) := Banks.store s.reg (fun _ : Fin Queue.R => Word.nil) s.heap

theorem searchTickets_runs {s : Mem} {xs : List Event} {frame phy : Heap}
    (a : SearchInput s xs frame phy) :
    ∃ t qs rs, searchTickets.Runs (searchArgs s) t
      (239*xs.length+93+Queue.cost rs) (s.size+xs.length) ∧
      LocalSearch.Result xs frame t.heap qs rs := by
  obtain ⟨u,b,g,qs,rs,go,sp,done,nil,top⟩ := LocalSearch.loop_runs a.stream a.split a.tape
    a.cap a.sub a.single a.start a.nil (fun _ => .nil) rfl
  obtain ⟨t,run,hp,_⟩ := freeSpine_runs (s:=u) 3 9 1 8 (by decide) (by decide) (by decide)
    sp.eq sp.sep a.keys a.unique (by rw [top];exact a.tape.path)
  have cap := a.cap
  have sz : u.size ≤ s.size+xs.length := go.output_size
  refine ⟨_,qs,rs,(Routine.seq_runs (Fin.castAdd Queue.R 8) go
    ((freeSpine 3 9 1 8).bank_runs b run)).mono (by rw [List.length_map];omega)
    (max_le le_rfl sz),?_⟩
  change LocalSearch.Result xs frame t.heap qs rs
  rw [hp];exact done

end DCH.Unified.Merger.DisjointCoreBack
