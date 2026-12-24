module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalQueue
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalFusion
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Fusion Dispatch
open scoped Classical

variable {side : Bool}

namespace Phase
variable {s t : State} {xs : List SiteData} {b : Queue}

theorem FinalQueue.state (input : FinalQueue s xs) (seen : Reach s xs t b) :
    FinalQueue t b.todo ∧ t.size ≤ s.size ∧ b.tested = 0 ∧ b.picked = 0 := by
  induction seen with
  | base => exact ⟨input,le_rfl,rfl,rfl⟩
  | @step u v y z p q l r w tail done a c sites spent _ _ data pop out _ ih =>
    have tag := (ih.1.cells z List.mem_cons_self).1
    rw [tag] at out ⊢
    obtain ⟨more,sz,rfl,rfl⟩ := ih.1.advance data pop out
    exact ⟨more,sz.trans ih.2.1,ih.2.2⟩

theorem FinalQueue.valid (input : FinalQueue s xs) (zero : saved s (arg 9) = .nil) :
    Valid s xs (s.size+1) 0 0 := by
  refine ⟨fun seen => seen.zero zero,?_,?_,?_⟩
  · intro t b seen
    obtain ⟨_,sz,a,b⟩ := input.state seen
    exact ⟨sz.trans (Nat.le_succ _),a.le,b.le⟩
  · intro t _ _ _ seen
    exact (input.state seen).1.head
  intro t z tail done a b seen
  obtain ⟨h,sz,_⟩ := input.state seen
  obtain ⟨p,q,l,r,data⟩ := h.ready
  exact ⟨by rw [(h.cells _ List.mem_cons_self).1];exact Nat.succ_le_succ sz,
    h.head,p,q,l,r,_,data.site,data⟩

end Phase

variable {s : State} {d : WindowData} {J : Inputs} {G : Finset Point}
    {old : ℕ} {xs ys : List SiteData}

theorem OpenedSite.empty_root {lane z} (data : OpenedSite s lane z) (empty : z.inner = []) :
    z.handle = .nil ∧ z.storage = ∅ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,tree⟩ := data.tree
  have eq : z.entries = [] := by simp [SiteData.entries,empty]
  split at tree
  · rw [eq] at tree
    obtain ⟨_,h⟩ := tree
    exact ⟨(SplitterFast.closed_empty h).1,(SplitterFast.closed_empty h).2.2⟩
  obtain ⟨_,h,_⟩ := tree
  exact ⟨(SplitterFast.root_nil h).1.mpr eq,(SplitterFast.root_nil h).2 eq⟩

theorem OpenedFrame.terminal_queue (input : OpenedFrame s d J G old xs)
    (nil : saved s (Emit.source 2) = .nil)
    (cells : ∀ z ∈ xs, action z = .terminal ∧ z.inner = []) :
    Phase.FinalQueue s xs := by
  refine ⟨input.head,input.rows,?_,input.distinct,nil,input.events_nil⟩
  intro z m
  obtain ⟨act,empty⟩ := cells z m
  have row := input.sites z m
  exact ⟨act,(row.empty_root empty).1,empty,row.separate,(input.flags z m).1⟩

theorem window_phaseOne_valid_terminals (input : OpenedFrame s d J G old xs)
    (nil : saved s (Emit.source 2) = .nil)
    (cells : ∀ z ∈ xs, action z = .terminal ∧ z.inner = []) :
    Phase.Valid s xs (s.size+1) 0 0 :=
  (input.terminal_queue nil cells).valid input.zero

theorem fuse_to_phaseTwo_terminals {f : Heap} {js : List Job} (built : Engine.Fused side s f js xs ys)
    (bounds : ∀ j ∈ js, Job.endpoints j f)
    (nil : saved s (Emit.source 2) = .nil) (events : saved s (Emit.source 3) = .nil)
    (nd : (ys.reverse.flatMap SiteData.ids).Nodup)
    (cells : ∀ y ∈ ys, action y = .terminal ∧ y.inner = [] ∧ SeparateBounds y) :
    Phase.Valid (candidates side s) ys.reverse (s.size+1) 0 0 := by
  obtain ⟨head,_,zero,rows,trees,_⟩ := built.rows bounds
  have keep := preserved_candidates side s
  apply Phase.FinalQueue.valid _ zero
  refine ⟨head,rows,?_,nd,(keep _ (by unfold Protected;decide)).trans nil,
    (keep _ (by unfold Protected;decide)).trans events⟩
  intro z m
  obtain ⟨act,empty,sep⟩ := cells _ (List.mem_reverse.mp m)
  have tree := trees z m
  have rep := tree.tree
  rw [show z.entries = [] by simp [SiteData.entries,empty]] at rep
  refine ⟨act,(SplitterFast.closed_empty rep).1,empty,sep,?_⟩
  rw [← tree.closed,show {z with closed := z.closed} = z from rfl,tree.flags.1]
  simp (disch := apply slots_ne;decide) only
    [reg_saved,candidates,Store.put,Function.update_of_ne,Function.update_self]

end DCH.Unified.Merger.DisjointCoreTwoPhase
