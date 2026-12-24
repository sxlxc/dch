module

public import DCH.Hull.ChartSlotPeelShelterUpdate
public import DCH.Hull.ChartSlotPeelShelterUnlinked
import Mathlib.Tactic

/-! The public predecessor field of a lower handle certifies which repair routine to use. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)


open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)

def Initial (q : Wire.Mounted H J d S T A B i j child leaf root) :=
  ∀p∈(inputsAt false S T).visible,
    Wire.word J (locate q.fork.lowerCache.entries p) 1=some .nil

def InstalledPair (q : Wire.Mounted H J d S T A B i j child leaf root) :=
  Indexed q ∧ (Initial q ∨ Online q)

theorem staged_initial (b : Wire.Wired H J d S T A B i j child leaf root)
    (edit : Write.Changes J K (b.fork.lowerCache.a++b.fork.lowerCache.b)) :
    Initial (staged b edit) := by
  intro p hp
  let c := b.fork.lowerCache
  have first := Merger.Physical.SharedHandle.Creation.Unlinked.created_blank c.ready c.call p hp
  have own : locate c.entries p∈c.rows :=
    private_addr c.ready (List.mem_map_of_mem hp)
  apply (edit.field _ 1 (by decide)).trans
  change Wire.word J (locate c.entries p) 1=some .nil
  rw [Wire.word,FingerTree.Code.read,b.unchanged (List.mem_append_left _ own)]
  exact Merger.Physical.SourceSplice.Extends.read c.after_ first

variable {l r : BlockState.Store rep} {w' : Word}
set_option maxRecDepth 4096 in
theorem create_installed (hs : Merger.Spec op rep φ C) (s : Store 16 9)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (a : Root d s.heap l.lines w) (b : Root d s.heap r.lines w')
    (first : s.reg 12=w) (second : s.reg 15=w') :
    let z := (BlockState.primary hs).join l r
    ∃ t child leaf root,
      join.Runs s t (134*z.time) (s.size+3*z.time) ∧
      (∃ q : Wire.Mounted s.heap t.heap d l.lines r.lines a.cells b.cells
        a.node b.node child leaf root,InstalledPair q) ∧
      Extends s.heap t.heap ∧ t.reg 13=.ptr root ∧ t.reg 12=.ptr child ∧ t.reg 15=.ptr leaf ∧
      Present z.ret ∧ Nonempty (Root d t.heap z.ret.lines (t.reg 13)) := by
  obtain ⟨h,child,leaf,root,birth,⟨fork⟩,more,top,mid_,empty_⟩ :=
    JoinFork.two_levels_runs s d l.lines r.lines a.cells b.cells a.node b.node a.thread b.thread
      a.hull b.hull (first.trans a.handle) (second.trans b.handle)
  obtain ⟨u,go,fixed,⟨q⟩⟩ :=
    Wire.both_runs h fork dis a.thread b.thread a.hull b.hull mid_ top
  obtain ⟨t,scan,kept,edit,anchors⟩ :=
    seed_runs u q.image ((fixed 12 (by decide)).trans mid_)
      (a.thread.extend q.extends_) (b.thread.extend q.extends_) a.hull.points b.hull.points
  let ready := staged q edit
  obtain ⟨present,bound⟩ := Wire.full_charge hs left right dis
  have base := base_charge hs left right dis
  rw [←a.length,←b.length] at bound
  have run := Routine.seq_runs 0 birth go
  have header := (kept 13 (by decide)).trans ((fixed 13 (by decide)).trans top)
  refine ⟨t,child,leaf,root,(Routine.seq_runs 0 run scan).mono (by omega) ?_,
    ⟨ready,staged_indexed q edit anchors,.inl (staged_initial q edit)⟩,ready.extends_,header,(kept 12 (by decide)).trans
      ((fixed 12 (by decide)).trans mid_),
    (kept 15 (by decide)).trans ((fixed 15 (by decide)).trans empty_),present,?_⟩
  · have := birth.output_size
    have := go.output_size
    omega
  rw [show ((BlockState.primary hs).join l r).ret.lines = l.lines∪r.lines from
    (BlockState.primary hs).join_set l r dis]
  exact ⟨root,ready.fork.upper,header,ready.parent.level,ready.fork.upperHull,
    by simp [FingerTree.Code.read,ready.parent.data,JoinLevel.header],
    paths ready a.hull b.hull a.vertical b.vertical⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
