module

public import DCH.Merger.Machine.ReplaceStartTargets

/-! Allocate one permanent event and one temporary work item per
crossing. Recursion pays for stack space. The logical address map is
recovered from the resulting stream of distinct event addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup
namespace Source
variable {I : Inputs} {h : Storage} {A B : List Cell} {loc : Point→ℕ}
    {room : Point → Bool → ℕ} {ids : List ℕ} {out : Mem}

open Reclaim (Keeps)
namespace Layout
variable {u : Layout} {k : Storage} {j : ℕ} {q : Point}

open Matching
variable {t : Leads} {ms : List Match} {v : Match} {dir : ℕ} {addr : Tagged→ℕ}
  {z : Tagged} {g : Bool}

structure Batch where
  heap : Storage
  jobs : List Job

/-- Charge one test and advance, pushing and popping the match,
six pointer reads, a column read, two allocations and initialization
of the event and the nine-word work item. -/
def allocate (h : Storage) : List Match → TimeM ℕ Batch
  | [] => do TimeM.tick 1; pure ⟨h,[]⟩
  | v::vs => do
    TimeM.tick 34
    let tail ← allocate h vs
    let i := EventPacket.fresh tail.heap
    let ends := targets tail.heap i v
    pure ⟨tail.heap.insert i (eventWords ends v.tag),(ends,v)::tail.jobs⟩

theorem allocate_time (h : Storage) (ms : List Match) :
    (allocate h ms).time=34*ms.length+1 := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [allocate]
    simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons,ih]
    omega

structure Allocated (u : Layout) (I : Inputs) (h : Storage) (ms : List Match)
    (b : Batch) (addr : Tagged→ℕ) : Prop where
  stable : ∀i∈h.keys,Keeps h b.heap i
  size : b.heap.keys.card=h.keys.card+ms.length
  jobs : b.jobs=ms.map (u.job addr)
  distinct : ((ms.map Match.tag).map addr).Nodup
  private_ : ∀z∈ms.map Match.tag,addr z∉h.keys
  filled : ∀z∈ms.map Match.tag,Filled I u.locateAt b.heap z (addr z)

theorem Known.allocate (p : u.Known h I t)
    (ok : ∀v∈ms,v.Valid I t) (once : (ms.map Match.tag).Nodup) :
    ∃addr,u.Allocated I h ms (Layout.allocate h ms).ret addr := by
  induction ms with
  | nil => exact ⟨fun _ => 0,fun _ _ => rfl,rfl,rfl,.nil,fun _ m => (by cases m),
      fun _ m => by cases m⟩
  | cons v vs ih =>
    obtain ⟨different,rest⟩ := List.nodup_cons.mp once
    obtain ⟨addr,a⟩ := ih (fun _ m => ok _ (.tail _ m)) rest
    let b := (Layout.allocate h vs).ret
    let i := EventPacket.fresh b.heap
    let addr' := Function.update addr v.tag i
    have fresh : i∉b.heap.keys := EventPacket.absent _
    have front : addr' v.tag=i := Function.update_self ..
    have back : ∀z∈vs.map Match.tag,addr' z=addr z := by
      intro z m
      exact Function.update_of_ne (fun e : z=v.tag => different (e ▸ m)) _ _
    have more : ∀j∈b.heap.keys,Keeps b.heap (paintNew b.heap i v) j := by
      intro j m
      exact Finmap.lookup_insert_of_ne _ (fun eq => fresh (eq ▸ m))
    have before : ∀j∈h.keys,j∈b.heap.keys := fun j m => (a.stable j m).live m
    have none : i∉h.keys := fun m => fresh (before i m)
    have cur := p.stable a.stable
    have next := ok _ List.mem_cons_self
    let out : Batch := ⟨paintNew b.heap i v,(Layout.targets b.heap i v,v)::b.jobs⟩
    change ∃addr,u.Allocated I h (v::vs) out addr
    refine ⟨addr',?_,?_,?_,?_,?_,?_⟩
    · intro j m
      exact (show out.heap.lookup j=b.heap.lookup j from more j (before j m)).trans (a.stable j m)
    · change (paintNew b.heap i v).keys.card=_
      have card : b.heap.keys.card=_ := a.size
      rw [paintNew,insertKeys,Finset.card_insert_of_notMem fresh,card,List.length_cons,Nat.add_assoc]
    · have jobs : b.jobs=vs.map (u.job addr') := by
        rw [show b.jobs=_ from a.jobs]
        apply List.map_congr_left
        intro w m
        unfold job
        rw [back _ (List.mem_map_of_mem m)]
      change (Layout.targets b.heap i v,v)::b.jobs=_
      rw [jobs,List.map_cons,cur.targets next]
      simp only [job,front]
    · rw [List.map_cons,List.map_cons,front,List.map_congr_left back]
      refine List.nodup_cons.mpr ⟨?_,a.distinct⟩
      intro mem
      obtain ⟨z,m,eq⟩ := List.mem_map.mp mem
      exact fresh (eq ▸ (a.filled z m).live)
    · intro z m
      rcases List.mem_cons.mp m with rfl | m
      · rwa [front]
      · rw [back _ m]
        exact a.private_ _ m
    · intro z m
      rcases List.mem_cons.mp m with rfl | m
      · rw [front]
        exact cur.fill next i
      · rw [back _ m]
        exact (a.filled z m).stable (more _ (a.filled z m).live)

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
