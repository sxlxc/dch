module
public import DCH.Unified.Merger.DisjointCoreWindow.ReleaseDeck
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

theorem separated {k : Heap} (graph : Graph x r k) (t : Store R_win 10) (d : Bool) :
    List.Disjoint ((cleanedCuts x t d).flatMap Cut.ids) ((cleanedCuts x t (!d)).flatMap Cut.ids) := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp graph.unique).2).1).2.1
  rw [List.flatMap_append] at nd
  have sep := (List.nodup_append.mp nd).2.2
  rw [cleaned_ids,cleaned_ids]
  cases d
  · exact fun _ m n => sep _ m _ n rfl
  exact fun _ m n => sep _ n _ m rfl

structure Ready (r : ℕ) (x : Data) (a : Anchors) (lo hi : Loc)
    (s : Store R_win 10) (core : Heap) : Prop where
  both : ∀ d, Deck core r d (cleanedCuts x s d)
  sep : ∀ d, List.Disjoint ((cleanedCuts x s d).flatMap Cut.ids) ((cleanedCuts x s (!d)).flatMap Cut.ids)
  root : s.reg (win 31) = .ptr r
  left : s.reg (win 45) = optPtr lo.shortcut
  center : s.reg (win 46) = optPtr a.pivot.shortcut
  right : s.reg (win 47) = optPtr hi.shortcut

theorem ready
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (q : Queued x r b flip a lo hi v t f zs) {core saved : Heap}
    (sp : Split t.heap core (saved ∪ f)) (frame : QueueFrame x r b flip a lo hi t core saved) :
    Ready r x a lo hi t core := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨root,left,center,right⟩ := out.candidates
  exact ⟨queued_decks out q sp frame,separated live.graph t,
    (q.keep 31 (by decide)).trans root,(q.keep 45 (by decide)).trans left,
    (q.keep 46 (by decide)).trans center,(q.keep 47 (by decide)).trans right⟩

theorem queued_release {core : Heap} {c : Cut}
    (a₀ : Ready r x a lo hi s core) (part : Split s.heap core f)
    (m : c ∈ x.cuts b) (owner : a.pivot.shortcut = some c.addr) :
    ∃ t g, releaseQueuedCut.Runs s t 28 s.size ∧ Split t.heap g f ∧
      Deck g r b (((x.cuts b).erase c).map (scrubCut s)) ∧
      Deck g r (!b) (cleanedCuts x s (!b)) ∧ c.addr ∉ t.heap ∧ t.size + 3 = s.size ∧
      t.heap.keys = c.eraseKeys s.heap.keys ∧ (∀ j, t.reg (win j) = s.reg (win j)) ∧
      ∀ i, i ≠ r → i ∉ (x.cuts b).flatMap Cut.ids → g.lookup i = core.lookup i := by
  obtain ⟨l,z,e⟩ := List.append_of_mem m
  have p := a₀.both b
  have dis := a₀.sep b
  have eq : cleanedCuts x s b = l.map (scrubCut s) ++ scrubCut s c :: z.map (scrubCut s) :=
    by simp [cleanedCuts,e]
  have nd := (List.nodup_cons.mp p.unique).2
  rw [cleaned_addrs,e] at nd
  have off : c ∉ l := fun hit => (List.nodup_append.mp (List.Nodup.of_map _ nd)).2.2
    _ hit _ List.mem_cons_self rfl
  rw [eq] at p dis
  have cur : s.reg (win 46) = .ptr (scrubCut s c).addr := by rw [a₀.center,owner];rfl
  obtain ⟨y,g,go,sp,deck,other,free,sz,keys,regs,same⟩ :=
    p.release (a₀.both (!b)) dis part cur a₀.root
  rw [← eq,cleaned_ids] at same
  refine ⟨y,g,go,sp,?_,other,free,sz,keys,regs,same⟩
  rw [e,List.erase_append_right _ off,List.erase_cons_head,List.map_append];exact deck

theorem queued_ready_runs (rep : CoreRep D r I K u cost h) (fixed : ChordInput r h b)
    (edit : PerturbedEdit I K b p xs J G flip) (part : Split s.heap h f)
    (cur : (mainBank s).reg 0 = .ptr (u p)) (root : (mainBank s).reg 9 = .ptr r)
    (input : Supplied D f ((mainBank s).reg 1) flip xs) :
    ∃ t u' x a lo hi zs, (queuedSpliceRoutine flip).Runs s t
      (C_queue * (1+xs.length)) (C_core * volume I + C_queue_space * (1+xs.length) + f.keys.card) ∧
      QueuedOutput r I J G u u' b flip p xs f x a lo hi zs t ∧
      ∃ core saved, Split t.heap core (saved ∪ f) ∧ saved.Disjoint f ∧
        WindowQueue.Rows core zs ∧ Chains core (exteriorIds t x) ∧
        QueueFrame x r b flip a lo hi t core saved ∧ Ready r x a lo hi t core := by
  obtain ⟨t,_,u',x,a,lo,hi,zs,run,_,out,q⟩ := queuedSplice_runs rep fixed edit part cur root input
  obtain ⟨core,saved,sp,dis,rows,paths,frame⟩ := q.finalFrame
  exact ⟨t,u',x,a,lo,hi,zs,run,q.output out,core,saved,sp,dis,rows,paths,frame,
    ready out.splice q sp frame⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
