module
public import DCH.Unified.Merger.DisjointCoreWindow.ProbeCache
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
open SymbolicApply

def lineOf (c : Cut) : SymShortcut := ⟨c.left.point,c.right.point⟩

inductive Candidate (x : Data) (b : Bool) (a : Anchors) : Choice → Prop
  | empty (empty : a.pivot.shortcut = none) : Candidate x b a none
  | linked (c : Cut) (mem : c ∈ x.cuts b) (owner : a.pivot.shortcut = some c.addr) :
    Candidate x b a (some (c.addr,lineOf c))

theorem candidate_stored
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (_q : Queued x r b flip a lo hi v t f zs) {core rest : Heap}
    (part : Split t.heap core rest) (rd : Ready r x a lo hi t core) :
    ∃ choice, Candidate x b a choice ∧ CandStored t.heap (t.reg (win 46)) choice := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  have mp := anchor_lane ready.near (by simp : a.pivot ∈ [lo,a.pivot,hi])
  cases e : a.pivot.shortcut with
  | none => exact ⟨_,.empty e,by rw [rd.center,e];rfl⟩
  | some i =>
    have mem := live.graph.shortcut _ (inAll mp) i e
    rw [out.plan.side] at mem
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ml,mr⟩ := (rd.both b).points (scrubCut t c) (List.mem_map_of_mem mc)
    obtain ⟨p,q',lk⟩ := (rd.both b).payload (scrubCut t c) (List.mem_map_of_mem mc)
    refine ⟨_,.linked c mc e,?_⟩
    rw [rd.center,e]
    exact ⟨rfl,_,_,_,_,_,part.read lk,rfl,rfl,rfl,rfl,
      ⟨_,part.read ml,rfl,rfl,rfl⟩,
      ⟨_,part.read mr,rfl,rfl,rfl⟩⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
