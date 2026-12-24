module

public import DCH.Unified.Merger.GuardWindowBridge.Ticket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Schedule
open Queue
def body : CertRefine.Program :=
  .seq 8 (init.toRoutine 8) (.seq 8 scan (emit.toRoutine 8))
def loop : CertRefine.Program := repeatWhileNeq 0 8 8 body

variable {s : Mem} {es : Entries} {e : Event}

theorem issue (ptr : s.reg 0 = .ptr e.slot) (lk : s.heap.lookup e.slot = some e.row)
    (ls : Saved.Listing s.heap (s.reg 9) es) (cap : es.length ≤ 12) (nil : s.reg 8 = .nil) :
    let q := e.ticket es (s.heap.keys.sup Nat.succ) (s.reg 6)
    ∃ t, body.Runs s t 215 (s.size+1) ∧ t.heap = s.heap.insert q.addr q.data ∧
      t.reg 0 = e.row 3 ∧ t.reg 6 = .ptr q.addr ∧ t.reg 8 = .nil ∧ t.reg 9 = s.reg 9 := by
  intro q
  let u := ((((s.put 1 (e.row 0)).put 2 (e.row 1)).put 10 (e.row 0)).put 11 (e.row 1)).put 3 (s.reg 9)
  have ev : init.exec s = some u := by simp +decide [init,Step.seqList,Step.exec,Store.put,ptr,lk,u]
  obtain ⟨v,go,eq,ch,a,b,n,k⟩ := scan_runs (s:=u) (es:=es)
    (by rw [show u.reg 3 = s.reg 9 by simp [u,Store.put]];exact ls) (by simp +decide [u,Store.put,nil])
  have h : v.heap = s.heap := eq
  have acc : v.reg 6 = s.reg 6 := by simp +decide [b,u,Store.put]
  have sel : (v.reg 10,v.reg 11) = anchors es (e.row 0) (e.row 1) := by
    simpa +decide [u,Store.put,anchors] using ch
  obtain ⟨t,run,out,cur,top,m,j⟩ := emit_runs (s:=v) (e:=e)
    (by simp +decide [a,u,Store.put,ptr]) (h.symm ▸ lk) sel
  rw [h,acc] at out top
  have size : v.size = s.size := congrArg (fun f => f.keys.card) h
  refine ⟨t,(Routine.seq_runs 8 (Step.sound _ 8 ev).1 (Routine.seq_runs 8 go run)).mono
    ?_ ?_,out,cur,top,m.trans n,by simp +decide [j,k,u,Store.put]⟩
  · change 9+1+(14*es.length+1+1+35) ≤ _;omega
  change max s.size (max s.size (v.size+1)) ≤ _;omega

def headE (xs : List Event) := Arena.front (xs.map Event.slot) .nil

def Stream (frame base : Rows 10) (pool : Finset Point) (es : Entries) : List Event → Prop
  | [] => True
  | e::xs => frame.lookup e.slot = some e.row ∧ e.row 3 = headE xs ∧
    Valid base pool es e ∧ Stream frame base pool es xs

structure Acc (s : Mem) (g f saved base : Rows 10) (pool : Finset Point) (qs : List Ticket) : Prop where
  heap : s.heap = g ∪ (saved ∪ f)
  dis : g.Disjoint (saved ∪ f)
  keys : g.keys = (qs.map Ticket.addr).toFinset
  unique : (qs.map Ticket.addr).Nodup
  top : s.reg 6 = headQ qs
  slots : ∀ q ∈ qs, q.slot ∈ f
  tape : Tape (g ∪ f) base pool qs

theorem support {g f saved base : Rows 10} {pool : Finset Point} {qs : List Ticket}
    (a : Acc s g f saved base pool qs) {i : ℕ} (m : i ∈ touched qs) : i ∈ g ∪ f := by
  obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp m
  simp at hit
  rcases hit with rfl|rfl
  · exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp
      (a.keys.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hq))))
  exact Finmap.mem_union.mpr (.inr (a.slots q hq))

end Schedule

end DCH.Unified.Merger.GuardWindowBridge
