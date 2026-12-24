module
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Push
import Mathlib.Tactic

/-! Unlink a chunk and prepend all its entries to the output in one
constant-time operation, preserving all descriptors and splitter payloads. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Decode (Signal Tape Stacked Grouped Traced)
open Reverse (Entry Sheet Links)
open Refinement (Arena active Extra Whole Mode Roles Contacts Identified description mode)
open Launch (Report oldInner edited family StageWidth BankSize)
open Refresh (Parcel Packet)
open CertRefine.Seed (Contains)
open Probe (Count pos)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g : Heap} {r : Report} {tags : Roles}
  {d t v : Arena} {s : State} {i : Fin 24} {side : Bool}
  {ds : List Signal} {cs : List (List Signal)} {es ys : List Entry} {en : Entry}
  {k limit n : ℕ}

theorem Live.pop (a : Live x sd base d (ds::cs) es) :
    ∃ t, pop.Runs d t 13 d.size ∧ Moved d t ∧ Live x sd base t cs (entries ds ++ es) := by
  have body := a.rows.perm (split _)
  have heads : (cells (ds::cs) es).map Entry.addr =
      Decode.names (ds ++ cs.flatten) ++ es.map Entry.addr := by
    rw [cells,List.map_append,pending,names a.kept,List.flatten_cons]
  rw [heads] at body
  have sep := List.nodup_append'.mp body.unique
  have nd := List.nodup_append'.mp sep.1
  obtain ⟨t,run,moved,edit,tape,head,ptr,stack⟩ := pop_runs a.stack a.head a.nil nd.1
  have perm : (cells (ds::cs) es).Perm (cells cs (entries ds ++ es)) := by
    simp only [cells,pending,entries,List.flatten_cons,List.filterMap_append,List.append_assoc]
    exact List.perm_append_comm_assoc _ _ _
  have incl : Decode.names ds ⊆ Decode.names (ds ++ cs.flatten) := by
    rw [Decode.names,Decode.names,List.map_append];exact fun _ m => List.mem_append_left _ m
  have old := links_move (g:=t.heap) a.link (fun _ m =>
    edit.away _ fun p => nd.2.2 (incl p) m)
  rw [a.ptr] at tape ptr
  have ok : ∀ q ∈ ds, Decode.keep q = true := fun q m =>
    a.kept q (List.mem_append_left _ m)
  obtain ⟨links,pos⟩ := linked tape old ok
  refine ⟨t,run,moved,?_,?_,links,ptr.trans pos,
    (moved.saved' _ (by decide : arg 9 ≠ arg 3)).trans a.nil,stack,head,
    fun q m => a.kept _ (List.mem_append_right _ m)⟩
  · apply Region.perm _ (perm.flatMap_right _)
    apply a.rows.update edit.keys
    intro i m
    exact edit.away _ fun n => body.free i
      (List.mem_append_left _ (List.mem_append_left _ (incl n))) m
  intro e m
  have old := perm.mem_iff.mpr m
  apply Reverse.Entry.live_tail (a.body _ old)
  intro i mi
  exact edit.away _ fun n =>
    sep.2.2 (List.mem_append_left _ (incl n)) (List.mem_flatMap.mpr ⟨_,old,mi⟩)

private theorem retained {S T : Finset Point} {H : Finset Shortcut}
    {os gs : List Decode.Op} {bs : List (StoredBand S T H)}
    (order : Decode.Order τ os bs gs) (o : Decode.Op) (h : o ∈ gs) :
    Decode.keep (.turn o) = true := by
  induction order with
  | pause => obtain rfl := List.mem_singleton.mp h;rfl
  | select _ _ l r => exact (List.mem_append.mp h).elim r l
  | invert _ _ _ l r =>
    rcases List.mem_append.mp h with m|m
    · exact r m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    exact l m

theorem kept {S T : Finset Point} {H : Finset Shortcut}
    {W : EdgeWindows S (discretize T H)} {rs : List (Refine.Report S T H)}
    {items : List (Mixed.Sweep.Item S T H)} (a : Grouped τ W items rs cs) :
    ∀ q ∈ cs.flatten, Decode.keep q = true := by
  induction a with
  | nil => simp
  | previous _ ih =>
    intro q m
    rcases List.mem_cons.mp m with rfl|h
    · rfl
    exact ih _ h
  | scan _ order _ ih =>
    intro q m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨o,mem,rfl⟩ := List.mem_map.mp h
      exact retained order _ mem
    exact ih _ h


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
