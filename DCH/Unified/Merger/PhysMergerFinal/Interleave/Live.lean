module
public import DCH.Unified.Merger.PhysMergerFinal.Interleave.Branch
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Transfer
import Mathlib.Tactic

/-! Keep the linked output apart from the not-yet-drained chunks. Only
header links change when a chunk is moved. -/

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

def entries (ds : List Signal) := ds.filterMap Entry.ofSignal

def pending (cs : List (List Signal)) := entries cs.flatten

def cells (cs : List (List Signal)) (es : List Entry) := pending cs ++ es

structure Live (x : Data) (sd : Bool) (base : Heap) (d : Arena)
    (cs : List (List Signal)) (es : List Entry) : Prop where
  rows : Region d.heap base ((cells cs es).flatMap Entry.ids)
  body : ∀ e ∈ cells cs es, e.live x sd d.heap
  link : Links d.heap es
  ptr : saved (active d) (arg 3) = Reverse.cur es
  nil : saved (active d) (arg 9) = .nil
  stack : Stacked d.heap cs
  head : (active d).reg (port 0) = Decode.stackTop cs
  kept : ∀ q ∈ cs.flatten, Decode.keep q = true

theorem Live.sheet (a : Live x sd base d [] es) : Sheet x sd base d.heap es :=
  ⟨a.rows,a.link,a.body⟩

theorem split (es : List Entry) : (es.flatMap Entry.ids).Perm
    (es.map Entry.addr ++ es.flatMap (fun e => e.ids.tail)) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    rw [List.flatMap_cons,e.head]
    apply List.Perm.cons
    exact (ih.append_left _).trans (by
      simp only [List.flatMap_cons]
      exact List.perm_append_comm_assoc _ _ _)

theorem names (ok : ∀ q ∈ ds, Decode.keep q = true) :
    (entries ds).map Entry.addr = Decode.names ds := by
  induction ds with
  | nil => rfl
  | cons o ds ih =>
    have step := ih (fun _ m => ok _ (.tail _ m))
    have pos := ok o List.mem_cons_self
    cases o with
    | prior => exact congrArg (List.cons _) step
    | turn op => cases op <;> first | exact congrArg (List.cons _) step | contradiction

theorem linked (tape : Tape g (Reverse.cur es) ds) (prev : Links g es)
    (ok : ∀ q ∈ ds, Decode.keep q = true) :
    Links g (entries ds ++ es) ∧
      Decode.start ds (Reverse.cur es) = Reverse.cur (entries ds ++ es) := by
  induction ds with
  | nil => exact ⟨prev,rfl⟩
  | cons o ds ih =>
    obtain ⟨rd,more⟩ := tape
    obtain ⟨tail,head⟩ := ih more (fun _ m => ok _ (.tail _ m))
    rw [head] at rd
    have pos := ok o List.mem_cons_self
    cases o with
    | prior => exact ⟨⟨rd,tail⟩,rfl⟩
    | turn op => cases op <;> first | exact ⟨⟨rd,tail⟩,rfl⟩ | contradiction

theorem links_move (old : Links h es) (eq : ∀ i ∈ es.map Entry.addr, g.lookup i = h.lookup i) :
    Links g es := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨(eq _ List.mem_cons_self).trans old.1,ih old.2 (fun _ m => eq _ (.tail _ m))⟩

theorem append_links (a : Live x sd base d cs es)
    (inc : Contains d.heap g) : Links g es := by
  apply links_move a.link
  intro i m
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp m
  have key : e.addr ∈ d.heap := (a.rows.domain _).mpr (.inl
    (List.mem_flatMap.mpr ⟨_,List.mem_append_right _ mem,e.mem⟩))
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp key
  exact (inc _ _ rd).trans rd.symm

theorem stack_mono (stack : Stacked h cs) (inc : Contains h g) :
    Stacked g cs := by
  induction cs with
  | nil => trivial
  | cons ds cs ih =>
    refine ⟨?_,ih stack.2⟩
    cases ds with
    | nil => exact stack.1
    | cons => exact ⟨inc _ _ stack.1.1,stack.1.2.mono inc⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Interleave
