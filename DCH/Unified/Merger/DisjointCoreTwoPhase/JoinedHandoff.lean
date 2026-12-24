module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackTape
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionHandoff
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ArchiveHead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open DCH.Unified.JoinDelete
open Fusion Engine
open SplitterFast (Wrapped JoinedRep)

variable {s u : State} {xs : List SiteData} {a : Phase.Queue} {z : SiteData} {p : Word}
    {rays picks i : ℕ} {f : Heap} {span : ReverseSpan} {c : ProtectedColoring z.entries.length}

/-- An archived joined handle already contains both trees and the packet.
No opening credit or auxiliary heap is needed to put this job on the tape. -/
theorem phaseOne_to_fuse_joined
    (first : PhaseResult s u xs a rays picks i) (initial : saved s (arg 3) = .nil)
    (done_ : a.done = [z]) (zero : saved u (cell 25) = .nil)
    (tree : Wrapped true JoinedRep z.handle z.entries c z.splitterPhi z.storage)
    (len : z.keys.length = z.inner.length) (data : span.Loaded u f)
    (part : Split u.heap (z.storage.insert z.addr (siteRow z p .nil)) f)
    (diff : z.addr ∉ z.storage) :
    ∃ t j, packJoined.Runs u t 63 u.size ∧ t.size = u.size ∧
      saved t (arg 3) = .nil ∧ TapeAt t a f [j] ∧
      j.lo = z.lo ∧ j.hi = z.hi ∧ j.items = z.entries ∧ j.vs = span.vs ∧
      j.revLo = span.lo ∧ j.revHi = span.hi ∧
      ∀ k, k ≠ arg 3 → k ≠ cell 25 → saved t k = saved u k := by
  have cur := first.visited.cursor initial
  rw [done_] at cur
  have empty : Tape ∅ (saved u (cell 25)) [] := by rw [zero];exact .nil
  obtain ⟨t,j,go,sz,hd,layout,l,h,it,vs,rl,rh,_,_,_,_,keep⟩ := pack_tape (p:=p) (a:=a) (zs:=[]) (js:=[]) cur tree len data (by simpa using part)
    (by simpa using diff) (rows_disjoint_comm (TieBookWrapper.emptySep _)) empty
    (by simp) done_ le_rfl
  exact ⟨t,j,go,sz,hd,layout,l,h,it,vs,rl,rh,keep⟩

def repackAndFuse (side : Bool) : Machine := .seq (port 27) packJoined (fuseAllRoutine side)

theorem repackAndFuse_runs (side : Bool)
    (first : PhaseResult s u xs a rays picks i) (initial : saved s (arg 3) = .nil)
    (done_ : a.done = [z]) (zero : saved u (cell 25) = .nil)
    (tree : Wrapped true JoinedRep z.handle z.entries c z.splitterPhi z.storage)
    (len : z.keys.length = z.inner.length) (data : span.Loaded u f)
    (part : Split u.heap (z.storage.insert z.addr (siteRow z p .nil)) f)
    (diff : z.addr ∉ z.storage)
    (lo : EndRows f z.lo) (hi : EndRows f z.hi)
    (rl : EndRows f span.lo) (rh : EndRows f span.hi) :
    ∃ v j left right work,
      (repackAndFuse side).Runs u v work (u.size + 46 + 2*span.vs.length) ∧
      Fused side v f [j] left right ∧ j.items = z.entries ∧
      Worklist v.heap right.reverse ∧ (∀ y ∈ right, ReverseTree side v.heap y) ∧
      (∀ x ∈ left, Clean v.heap x) ∧ Seed.Contains f v.heap ∧
      work + archiveReserve left + archiveReserve right ≤ siteReserve z + charges [j] + 73 := by
  obtain ⟨t,j,one,sz,_,layout,l,h,items,vs,rl',rh',_⟩ :=
    phaseOne_to_fuse_joined first initial done_ zero tree len data part diff
  obtain ⟨g,tape,split⟩ := layout.rows
  obtain ⟨v,left,right,k,two,made,_,_,stop,list,chain,nil,_,pay⟩ :=
    fuseAllRoutine_runs side tape split layout.paths
  have bounds : j.endpoints f := by
    rw [Job.endpoints,l,h,rl',rh']
    exact ⟨lo,hi,rl,rh⟩
  obtain ⟨sub,clean,trees,rows⟩ := made.rows (by simpa using bounds)
  have fee := layout.transfer
  rw [done_,show archiveReserve [z] = siteReserve z by simp [archiveReserve]] at fee
  refine ⟨v,j,left,right,_,(Routine.seq_runs (port 27) one two).mono le_rfl ?_,
    ⟨made,stop,list,chain,nil⟩,items,by simpa using rows [] trivial rfl,trees,clean,sub,by omega⟩
  simp only [space,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Job.room,vs]
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
