module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackSpan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete
open FingerTree24Mut (Step)
namespace Fusion

/-- A list of closed joined handles with readable opposite-lane endpoints.
The frame f contains the borrowed lane, cut and descriptor rows. -/
inductive JoinedList (f : Heap) : Heap → Word → List SiteData → Prop
  | nil : JoinedList f f .nil []
  | cons {h : Heap} {w p : Word} {zs : List SiteData} {z : SiteData}
      {r : ReverseSpan} {c : ProtectedColoring z.entries.length}
      (tail : JoinedList f h w zs)
      (tree : SplitterFast.Wrapped true SplitterFast.JoinedRep z.handle z.entries c z.splitterPhi z.storage)
      (len : z.keys.length = z.inner.length)
      (sorted : (Candidate.keys r.vs).Pairwise (· < ·))
      (path : Candidate.Segment f r.stop r.first r.vs.reverse)
      (sep : z.storage.Disjoint h) (fresh : z.addr ∉ z.storage ∪ h)
      (src : SpanSource f z r) :
      JoinedList f ((z.storage ∪ h).insert z.addr (siteRow z p w)) (.ptr z.addr) (z::zs)

theorem JoinedList.contains {f h w zs} (rows : JoinedList f h w zs) : Seed.Contains f h := by
  induction rows with
  | nil => exact fun _ _ lk => lk
  | cons _ _ _ _ _ sep fresh _ ih =>
    exact fun _ _ lk => Divide.include_insert fresh _ _ _ (TieBookWrapper.rightRead sep (ih _ _ lk))

theorem split_pack {s : State} {z : SiteData} {p w : Word} {d h : Heap}
    (part : Split s.heap ((z.storage ∪ h).insert z.addr (siteRow z p w)) d)
    (sep : z.storage.Disjoint h) (fresh : z.addr ∉ z.storage ∪ h) :
    Split s.heap ((z.storage ∪ d).insert z.addr (siteRow z p w)) h ∧
      z.addr ∉ z.storage ∪ d ∧ z.storage.Disjoint d := by
  have away : z.addr ∉ d := part.sep _ (Finmap.mem_insert.mpr (.inl rfl))
  have dis : (z.storage ∪ h).Disjoint d := fun j m => part.sep _ (Finmap.mem_insert.mpr (.inr m))
  obtain ⟨left,right⟩ := rows_disjoint_union_left.mp dis
  rw [Finmap.mem_union,not_or] at fresh
  refine ⟨⟨?_,?_⟩,?_,left⟩
  · rw [part.eq,← Finmap.insert_union,Finmap.union_assoc,rows_union_comm right,
      ← Finmap.union_assoc,Finmap.insert_union]
  · exact rows_disjoint_insert_left (rows_disjoint_union_left.mpr
      ⟨sep,rows_disjoint_comm right⟩) fresh.2
  exact fun m => (Finmap.mem_union.mp m).elim fresh.1 away

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
