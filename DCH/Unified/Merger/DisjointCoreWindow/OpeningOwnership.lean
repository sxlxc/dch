module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningRoutine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

variable {s t : Mem} {x : Data} {z y : SiteData} {h g k f : Heap}
  {zs ys : List SiteData} {a b : Finset ℕ} {d : Bool} {m n : ℕ} {table : ℕ → Cursor.Ends}

theorem Change.unique (ch : Change z y m a) (nd : z.ids.Nodup) : y.ids.Nodup := by
  obtain ⟨left,_,sep⟩ := List.nodup_append.mp nd
  rw [SiteData.ids,ch.addr,ch.bounds.1,ch.bounds.2,ch.owner,ch.storage]
  exact List.nodup_append.mpr ⟨left,Finset.nodup_toList _,fun i hi j hj =>
    sep i hi j (Finset.mem_toList.mpr (Finset.mem_sdiff.mp (Finset.mem_toList.mp hj)).1)⟩

theorem Batch.source (batch : Batch h table n zs ys m a) (my : y ∈ ys) :
    ∃ z ∈ zs, ∃ k gone w e, Change z y k gone ∧ Placed h y w e := by
  induction batch with
  | nil => contradiction
  | cons ch row _ ih =>
    rcases List.mem_cons.mp my with rfl|tail
    · exact ⟨_,.head _,_,_,_,_,ch,row⟩
    obtain ⟨u,hit,rest⟩ := ih tail
    exact ⟨_,.tail _ hit,rest⟩

theorem Batch.uniform (batch : Batch h table n zs ys m a)
    (pol : ∀ z ∈ zs, z.polarity = d) (my : y ∈ ys) : y.polarity = d := by
  obtain ⟨z,hit,_,_,_,_,ch,_⟩ := batch.source my
  exact (Handoff.same_polarity (y:=y) (z:=z) (congrArg Prod.fst ch.flags)).trans (pol z hit)

theorem Batch.freed (batch : Batch h table n zs ys m a) (i) (hit : i ∈ a) :
    ∃ z ∈ zs, z.handle = .ptr i ∧ i ∈ z.storage := by
  induction batch with
  | nil => simp at hit
  | cons ch _ _ ih =>
    rcases Finset.mem_union.mp hit with one|more
    · exact ⟨_,.head _,ch.freed _ one⟩
    obtain ⟨_,mem,ptr⟩ := ih more
    exact ⟨_,.tail _ mem,ptr⟩

theorem Batch.exact (batch : Batch h table n zs ys m a) (nd : (zs.flatMap SiteData.ids).Nodup) :
    (ys.flatMap SiteData.ids).Nodup ∧
    ∀ i, i ∈ ys.flatMap SiteData.ids ↔ i ∈ zs.flatMap SiteData.ids ∧ i ∉ a := by
  induction batch with
  | nil => simp
  | @cons l z y zs ys j k u v ch _ more ih =>
    obtain ⟨one,tail,sep⟩ := List.nodup_append.mp nd
    obtain ⟨uniq,eq⟩ := ih tail
    refine ⟨List.nodup_append.mpr ⟨ch.unique one,uniq,fun i hi t ht =>
      sep _ ((ch.ids _).mp hi).1 _ ((eq _).mp ht).1⟩,?_⟩
    intro i
    have west (m : i ∈ u) : i ∉ zs.flatMap SiteData.ids :=
      fun h => sep _ (storage_id (ch.freed _ m).2) _ h rfl
    have east (m : i ∈ v) : i ∉ z.ids := by
      obtain ⟨q,mq,_,st⟩ := more.freed i m
      exact fun h => sep _ h _ (List.mem_flatMap.mpr ⟨q,mq,storage_id st⟩) rfl
    rw [List.flatMap_cons,List.flatMap_cons,List.mem_append,List.mem_append,ch.ids,eq,Finset.mem_union]
    tauto

theorem Batch.small (batch : Batch h table n zs ys m a) : m ≤ 4 * zs.length := by
  induction batch with
  | nil => simp
  | cons ch _ _ ih =>
    rw [List.length_cons]
    have := ch.bound
    omega

theorem Batch.bound (batch : Batch h table n zs ys m a) :
    m ≤ 4 * ((zs.map fun z => z.entries.length).sum + zs.length) := by
  induction batch with
  | nil => simp
  | cons ch _ _ ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have := ch.bound
    omega

theorem Effect.release (log : Effect s.heap t.heap zs a) {P : Routine R_win 10} {work peak : ℕ}
    (run : P.Runs s t work peak) :
    ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last t),
      call.time ≤ work ∧ call.space ≤ peak ∧
      ∀ i ∈ a, ∃ u ∈ call.states, RetireQueue.Releases u i := by
  obtain ⟨last,halt,call,time,space,_,_,released,audit⟩ := RetireQueue.audit run
  refine ⟨last,halt,call,time,space,fun i hit =>
    (released i).mp (audit i (.inl (log.owned i hit).1) ?_)⟩
  rw [← Finmap.mem_keys,log.domain]
  exact fun hv => (Finset.mem_sdiff.mp hv).2 hit

end DCH.Unified.Merger.DisjointCoreWindow.Opening
