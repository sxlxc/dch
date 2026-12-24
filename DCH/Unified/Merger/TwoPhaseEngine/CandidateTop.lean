module
public import DCH.Unified.Merger.TwoPhaseEngine.StageCandidates
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

open Fusion
variable {zs : List SiteData} {base : Heap} {side : Bool} {lane : List Loc}

def heldRow (z : SiteData) (w : Word) := siteRow z .nil .nil (bracketL z.lo) (bracketR z.hi) w

theorem pushed_last (stack : Pushed side base w h (zs ++ [z])) :
    ∃ before, Pushed side base w before zs ∧
      h = (z.storage ∪ before).insert z.addr (heldRow z (Fusion.top zs w)) ∧
      z.storage.Disjoint before ∧ z.addr ∉ z.storage ∪ before ∧
      before.lookup z.lo.addr = some (boundRow z.lo) ∧
      before.lookup z.hi.addr = some (boundRow z.hi) ∧ BracketPaths before z.lo z.hi := by
  induction zs generalizing base w with
  | nil =>
    cases stack with
    | cons sep fresh lo hi _ _ paths tail =>
      cases tail
      exact ⟨_,.nil,rfl,sep,fresh,lo,hi,paths⟩
  | cons a as ih =>
    cases stack with
    | cons sep fresh lo hi shape tree paths tail =>
      obtain ⟨before,held,eq,off⟩ := ih tail
      rw [Fusion.top_cons]
      exact ⟨_,.cons sep fresh lo hi shape tree paths held,eq,off⟩

def popCandidate : Machine :=
  .seq (port 27) (Phase.prepare.toRoutine (port 27)) popAndClassifyRoutine

theorem pop_candidate (stack : Pushed side base .nil s'.heap (zs ++ [z]))
    (pos : s'.reg (port 0) = .ptr z.addr) :
    ∃ t, popCandidate.Runs s' t 61 s'.size ∧
      Dispatch.Popped (Phase.ready s' (Fusion.top zs .nil)) t z .nil .nil
        (bracketL z.lo) (bracketR z.hi) (Fusion.top zs .nil) := by
  obtain ⟨g,_,heap,_,_,lo,hi,_⟩ := pushed_last stack
  have header : s'.heap.lookup z.addr = some (heldRow z (Fusion.top zs .nil)) := by
    rw [heap];exact Finmap.lookup_insert _
  have sub := stack.rows.2 [] (by simp [Worklist]) rfl
  simp only [List.reverse_append,List.reverse_singleton,List.append_nil,List.singleton_append] at sub
  obtain ⟨_,_,_,_,_,_,_,left,right⟩ := sub.1
  obtain ⟨prep,_,_,_,cur⟩ := Phase.prepare_runs pos header
  obtain ⟨t,run,bank,eq,props⟩ := popAndClassifyRoutine_runs cur header left right
  exact ⟨t,(Routine.seq_runs (port 27) prep run).mono le_rfl (max_le le_rfl prep.output_size),
    eq,bank,props.1,props.2.1,props.2.2.1,props.2.2.2.1,props.2.2.2.2,run.output_size⟩


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
