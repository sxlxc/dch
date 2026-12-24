module
public import DCH.Unified.Merger.DisjointCoreBack.Collect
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

open GuardWindow GuardWindowBridge Schedule Queue Collect
open PointerBridgeSearch

def dividers (xs : List Event) := xs.map fun e => e.query.sep

structure QueueInput (s : Mem) (xs : List Event) (frame phy : Heap)
    extends SearchInput s xs frame phy where
  distinct : (dividers xs).Nodup
  separate : List.Disjoint (xs.map Event.slot) (dividers xs)
  present : ∀ i ∈ dividers xs, i ∈ frame

private theorem path {ps : List Pair} {base f h : Heap} {pool es}
    (a : LocalSearch.Stream f base pool es (ps.map event))
    (lk : ∀ p ∈ ps, h.lookup (loc p) = some (contact p.1 p.2)) : Path h ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨_,n,⟨_,v⟩,_,_,tail⟩ := a
    exact ⟨lk _ List.mem_cons_self,v.divider,n,ih tail (fun _ m => lk _ (.tail _ m))⟩

private theorem matched {qs : List Ticket} {rs : List SearchResult} {h : Heap}
    (a : List.Forall₂ (fun q r => Sound q r ∧ h.lookup q.slot = some (contact q r)) qs rs) :
    (qs.zip rs).map event = qs.map unpack ∧
    ∀ p ∈ qs.zip rs, h.lookup (loc p) = some (contact p.1 p.2) := by
  induction a with
  | nil => simp
  | cons m _ ih =>
    refine ⟨by simp [ih.1,event],?_⟩
    intro p n
    rcases List.mem_cons.mp n with rfl|k
    · exact m.2
    exact ih.2 _ k

abbrev QueueWidth := SearchWidth + 16
def bridgeQueueCoreRoutine := Banks.join searchTickets Collect.loop 8
def queueArgs (s : Mem) := Banks.store (searchArgs s).reg s.reg s.heap
def queueWork (n : ℕ) (rs : List SearchResult) := 264*n + 95 + Queue.cost rs
def queueRate := 3300 + 12*ptrSearchStepClock + 12*(ptrSearchInitClock+28)

structure Drained (xs : List Event) (f g : Heap) (qs : List Ticket) (rs : List SearchResult) : Prop where
  order : qs.map unpack = xs
  hits : List.Forall₂ Sound qs rs
  domain : g.keys = f.keys \ (xs.map Event.slot).toFinset
  keep : ∀ i ∉ xs.map Event.slot, i ∉ dividers xs → g.lookup i = f.lookup i
  records : ∀ p ∈ qs.zip rs, ∃ r, f.lookup (sep p) = some r ∧
    g.lookup (sep p) = some (saved p r)

theorem bridgeQueueCoreRoutine_runs {s : Mem} {xs : List Event} {f phy : Heap}
    (a : QueueInput s xs f phy) :
    ∃ t qs rs, bridgeQueueCoreRoutine.Runs (queueArgs s) t (queueWork xs.length rs)
      (s.size+xs.length) ∧ Drained xs f t.heap qs rs := by
  obtain ⟨u,qs,rs,go,search⟩ := searchTickets_runs a.toSearchInput
  let ps := qs.zip rs
  obtain ⟨ev,lk⟩ := matched search.written
  have order : ps.map event = xs := ev.trans search.order
  have l : ps.map loc = xs.map Event.slot := by rw [← order,List.map_map];rfl
  have d : ps.map sep = dividers xs := by rw [← order,dividers,List.map_map];rfl
  have tape : Path u.heap ps := path (base:=phy) (pool:=a.pool) (es:=a.entries) (f:=f) (by rw [order];exact a.stream)
    lk
  have live (p) (n : p ∈ ps) : sep p ∈ u.heap := by
    rw [← Finmap.mem_keys,search.keys,Finmap.mem_keys]
    exact a.present _ (d ▸ List.mem_map_of_mem n)
  obtain ⟨t,run,out⟩ := Collect.run (s:=⟨s.reg,u.heap⟩) tape
    (by rw [l]; exact a.single) (by rw [d]; exact a.distinct) (by rw [l,d];exact a.separate) live
    (by rw [order];exact a.start) a.nil
  have len : ps.length = xs.length := by simpa using congrArg List.length order
  have sz := go.output_size
  rw [len] at run
  refine ⟨_,qs,rs,(Banks.runs 8 go run).mono (by unfold queueWork;omega)
    (max_le le_rfl sz),search.order,search.hits,?_,?_,?_⟩
  · exact out.keys.trans (by rw [l,search.keys])
  · intro i m n
    exact (out.same i (by simp [cells,l,d,m,n])).trans (search.outside _ m)
  intro p m
  have n : sep p ∈ dividers xs := d ▸ List.mem_map_of_mem m
  obtain ⟨r,rd,w⟩ := out.rows p m
  exact ⟨_,(search.outside _ (fun k => a.separate k n)).symm.trans rd,w⟩

private theorem estimate (m k d x y : ℕ) (le : m ≤ 2*k+12) :
    264*m+95+(x*(d+m)+(y+28)*m+1) ≤ (3300+12*x+12*(y+28))*(1+k+d) := by
  have u := Nat.mul_le_mul_left x (show d+m ≤ 12*(1+k+d) by omega)
  have v := Nat.mul_le_mul_left (y+28) (show m ≤ 12*(1+k+d) by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm _ 12] at u v
  rw [Nat.add_mul (3300+_),Nat.add_mul 3300]
  omega

theorem Drained.work {xs : List Event} {f g : Heap} {qs rs} {L : List Point}
    (a : Drained xs f g qs rs) (bound : xs.length ≤ 2*L.length+12) :
    queueWork xs.length rs ≤ queueRate * (1+L.length+(departures qs rs).length) := by
  have len : qs.length = xs.length := by simpa using congrArg List.length a.order
  have eq := measured a.hits
  rw [len] at eq
  exact (congrArg (fun n => 264*xs.length+95+n) eq).le.trans
    (estimate xs.length L.length (departures qs rs).length ptrSearchStepClock ptrSearchInitClock bound)

end DCH.Unified.Merger.DisjointCoreBack
