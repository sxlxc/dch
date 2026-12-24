module

public import DCH.Hull.ChartSlotWireHeaderZero
import Mathlib.Tactic

/-! Initialize the private source anchors within the original physical Join bound, including empty operands. -/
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

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {l r : BlockState.Store rep} {w v : Word}

def join : Routine 16 9 := .seq 0 Wire.twoLevels seed

theorem join_growing : RecordFields.Growing join :=
  Wire.growing_two.seq seed_growing 0

/-- Even an empty/empty join still accounts for the index initializer. -/
theorem base_charge (hs : Merger.Spec op rep φ C) (left : Present l)
    (right : Present r) (dis : Disjoint l.lines r.lines) :
    5 ≤ ((BlockState.primary hs).join l r).time := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  have al : l.lines=a.lines := by simp [BlockState.Store.lines,show l.block=some a from ha]
  have bl : r.lines=b.lines := by simp [BlockState.Store.lines,show r.block=some b from hb]
  obtain ⟨f,hf,ran⟩ :=
    (BlockState.joinCall hs l r).property.evaluated a ha b hb (al ▸ bl ▸ dis)
  obtain ⟨t,e,_,_,_,_,ticks⟩ := ran.eval
  change 5 ≤ (BlockState.joinCall hs l r).val.time
  rw [ticks]
  simp only [Threaded.load]
  omega

def Indexed (q : Wire.Mounted H J d S T A B i j child leaf root) :=
  Anchors q.after_ q.fork.lowerCache.a q.fork.lowerCache.b A B ∧
  (∀a∈[q.fork.childDir,q.fork.lowerCache.l,q.fork.lowerCache.r],
    Wire.word q.after_ a 0=some .nil) ∧
  (∀a∈[q.fork.topDir,q.fork.upperCache.l,q.fork.upperCache.r],
    Wire.word q.after_ a 0=some .nil) ∧
  Wire.word q.after_ q.fork.childDir 2=some .nil ∧ Wire.word q.after_ q.fork.topDir 2=some .nil

theorem Indexed.current {q : Wire.Mounted H J d S T A B i j child leaf root}
    (stored : Indexed q) : Anchors J q.fork.lowerCache.a q.fork.lowerCache.b A B := by
  intro side x hx
  obtain ⟨y,hy,pt,anchor⟩ := stored.1 side x hx
  have part : x ∈ q.fork.lowerCache.a++q.fork.lowerCache.b := by
    cases side
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  have own : x.addr∈q.fork.lowerCache.rows :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) part))
  exact ⟨y,hy,pt,(q.single _ (q.private_ (List.mem_append_left _ own)) 7).trans anchor⟩

variable {q : Wire.Mounted H J d S T A B i j child leaf root}

theorem Indexed.lower_zero (stored : Indexed q)
    (a : ℕ) (ha : a∈[q.fork.childDir,q.fork.lowerCache.l,q.fork.lowerCache.r]) :
    Wire.word J a 0=some .nil := by
  have own : a∈q.fork.lowerCache.rows := List.mem_append_left _ (List.mem_append_left _ ha)
  exact (q.single a (q.private_ (List.mem_append_left _ own)) 0).trans (stored.2.1 _ ha)

theorem Indexed.upper_zero (stored : Indexed q)
    (a : ℕ) (ha : a∈[q.fork.topDir,q.fork.upperCache.l,q.fork.upperCache.r]) :
    Wire.word J a 0=some .nil := by
  have own : a∈q.fork.upperCache.rows := List.mem_append_left _ (List.mem_append_left _ ha)
  exact (q.single a (q.private_ (List.mem_append_right _ own)) 0).trans (stored.2.2.1 _ ha)

theorem Indexed.lower_empty (stored : Indexed q) :
    Wire.word J q.fork.childDir 2=some .nil := by
  have own : q.fork.childDir∈q.fork.lowerCache.rows :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  exact (q.single _ (q.private_ (List.mem_append_left _ own)) 2).trans stored.2.2.2.1

theorem Indexed.upper_empty (stored : Indexed q) :
    Wire.word J q.fork.topDir 2=some .nil := by
  have own : q.fork.topDir∈q.fork.upperCache.rows :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  exact (q.single _ (q.private_ (List.mem_append_right _ own)) 2).trans stored.2.2.2.2

theorem staged_indexed (b : Wire.Wired H J d S T A B i j child leaf root)
    (edit : Write.Changes J K (b.fork.lowerCache.a++b.fork.lowerCache.b))
    (anchor : Anchors K b.fork.lowerCache.a b.fork.lowerCache.b A B) :
    Indexed (staged b edit) :=
  ⟨anchor,fun a ha => (edit.field a 0 (by decide)).trans (b.lower_zero a ha),
    fun a ha => (edit.field a 0 (by decide)).trans (b.upper_zero a ha),
    (edit.field _ 2 (by decide)).trans b.lower_empty,
    (edit.field _ 2 (by decide)).trans b.upper_empty⟩

set_option maxRecDepth 4096 in
theorem create_runs (hs : Merger.Spec op rep φ C) (s : Store 16 9)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (a : Root d s.heap l.lines w) (b : Root d s.heap r.lines v)
    (first : s.reg 12=w) (second : s.reg 15=v) :
    let z := (BlockState.primary hs).join l r
    ∃ t child leaf root,
      join.Runs s t (134*z.time) (s.size+3*z.time) ∧
      (∃ q : Wire.Mounted s.heap t.heap d l.lines r.lines a.cells b.cells
        a.node b.node child leaf root,Indexed q) ∧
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
    ⟨ready,staged_indexed q edit anchors⟩,ready.extends_,header,(kept 12 (by decide)).trans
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
