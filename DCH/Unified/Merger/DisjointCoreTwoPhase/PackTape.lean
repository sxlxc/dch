module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackShape
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Engine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete
open SplitterFast (Wrapped JoinedRep)
open Engine
namespace Fusion

structure ReverseSpan.Loaded (r : ReverseSpan) (s : State) (f : Heap) : Prop where
  lo : saved s (arg 0) = .ptr r.lo.addr
  hi : saved s (arg 1) = .ptr r.hi.addr
  first : saved s (arg 5) = r.first
  stop : saved s (arg 6) = r.stop
  startL : saved s (arg 2) = r.startL
  startR : saved s (arg 4) = r.startR
  sorted : (Candidate.keys r.vs).Pairwise (· < ·)
  segment : Candidate.Segment f r.stop r.first r.vs.reverse

variable {s : State} {z : SiteData} {p w : Word} {f d h : Heap} {a : Phase.Queue}
    {r : ReverseSpan} {js : List Job} {zs : List SiteData} {c : ProtectedColoring z.entries.length}

theorem pack_tape (cur : saved s (arg 3) = .ptr z.addr)
    (tree : Wrapped true JoinedRep z.handle z.entries c z.splitterPhi z.storage)
    (len : z.keys.length = z.inner.length) (span : r.Loaded s f)
    (part : Split s.heap ((z.storage ∪ d).insert z.addr (siteRow z p w)) f)
    (diff : z.addr ∉ z.storage ∪ d) (sep : z.storage.Disjoint d)
    (tail : Tape d (saved s (cell 25)) js) (paths : ∀ j ∈ js, Job.ready j f)
    (done_ : a.done = z::zs) (pay : credit js ≤ archiveReserve zs) :
    ∃ t j, packJoined.Runs s t 63 s.size ∧ t.size = s.size ∧
      saved t (arg 3) = w ∧ TapeAt t a f (j::js) ∧
      j.lo = z.lo ∧ j.hi = z.hi ∧ j.items = z.entries ∧ j.vs = r.vs ∧
      j.revLo = r.lo ∧ j.revHi = r.hi ∧ j.first = r.first ∧ j.stop = r.stop ∧
      j.startL = r.startL ∧ j.startR = r.startR ∧
      ∀ k, k ≠ arg 3 → k ≠ cell 25 → saved t k = saved s k := by
  obtain ⟨v,b,⟨n,handle,new,storage⟩,xs,mid,ys,q,u,l,m,layout,items,ord,_,phi⟩ := tree
  obtain ⟨x,y,fields,ok,cost,g,pkt,sp⟩ := joined_parts layout phi items ord len span.sorted
  let j := r.job z x y mid
  rw [storage,← Finmap.insert_union] at part diff
  rw [storage] at sep
  have ne : n ≠ z.addr := fun e => diff (Finmap.mem_insert.mpr (.inl e.symm))
  have nd : n ∉ d := sep _ (Finmap.mem_insert.mpr (.inl rfl))
  have bd : b.Disjoint d := fun i mem => sep _ (Finmap.mem_insert.mpr (.inr mem))
  have args : ReversePorts s j := ⟨span.lo,span.hi,span.first,span.stop,span.startL,span.startR⟩
  obtain ⟨t,k,go,off,hp,hd,more,keep,sz⟩ := packJoined_runs cur (part.read (Finmap.lookup_insert _))
    handle (part.read ((Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _)))
    ne fields args rfl rfl
  rw [sp.eq] at bd
  obtain ⟨pd,gd⟩ := rows_disjoint_union_left.mp bd
  have sub : Split (b ∪ d) j.parts (d ∪ g) :=
    ⟨by rw [sp.eq,Finmap.union_assoc,rows_union_comm gd],
      rows_disjoint_union_right.mpr ⟨pd,sp.sep⟩⟩
  obtain ⟨split,fresh⟩ := rewrap part ne (fun m => (Finmap.mem_union.mp m).elim new nd)
    off j (saved s (cell 25))
  have packet : Splitter.Packet d mid (d ∪ g) := by
    simpa using Splitter.ClosedTree.framePacket pkt (rows_disjoint_comm gd)
  refine ⟨t,j,go,sz,more,⟨⟨_,?_,hp.symm ▸ split⟩,?_,?_⟩,rfl,rfl,ok.zip.symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,keep⟩
  · rw [hd]
    exact .cons tail ok packet sub (fun m => diff (Finmap.mem_insert.mpr (.inr m))) fresh
  · intro k mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact span.segment
    exact paths k m
  rw [done_]
  exact Nat.add_le_add cost pay

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
