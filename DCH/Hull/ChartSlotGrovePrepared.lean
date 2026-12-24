module

public import DCH.Hull.ChartSlotGroveClear
import Mathlib.Tactic

/-! The preparation routine reserves only fresh addresses and carries all subtrees of its input blocks. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


variable {x y z : Group.Cell} {xs ys zs : List Group.Cell} {a b n : ℕ} {s t : Group.Native.Work}

open Merger.Physical.BridgeCode (Script Atom ops assign)

variable {dest : Group.Cell} {m k_ : Rows 6} {e : RecordFields.Extra 3}

def LeafAt (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (H : Rows 9) (u : Group.Item) (l : Block rep) :=
  ∃p,u=.leaf p ∧ Rooted hs ranks d H p.block l

theorem resident (old : List.Forall₂ (LeafAt hs ranks d H) (xs.map Group.Cell.value) bs) :
    List.Forall₂ (Resident d H) (xs.map Group.Cell.value) bs := by
  apply List.Forall₂.imp _ old
  intro x u data
  obtain ⟨p,eq,r⟩ := data
  exact ⟨p,eq,r.visible⟩

theorem preparing (chain : Group.Line m a (xs++zs)) (ext : Extends H (RecordFields.heap e m))
    (old : List.Forall₂ (LeafAt hs ranks d H) (xs.map Group.Cell.value) bs)
    (away : Disjoint pool H.keys) (hold : pool⊆(RecordFields.heap e m).keys) :
    Queue hs ranks pool d (RecordFields.heap e m) xs bs := by
  induction xs generalizing bs with
  | nil =>
    cases old
    exact .nil
  | cons x xs ih =>
    obtain ⟨⟨row,rd,_,data⟩,tail⟩ := chain
    cases old with
    | cons head rest =>
      obtain ⟨p,eq,_,i,A,ptr,tree⟩ := head
      have root_ := data 3 (by decide)
      rw [eq] at root_
      have next : RecordFields.extend row (e x.addr) 3=p.block := root_
      refine .cons ⟨RecordFields.extend row (e x.addr),i,A,?_,next.trans ptr,
        tree.pad ext away hold⟩ (ih tail rest)
      rw [RecordFields.lookup,rd];rfl

theorem prepared (u : Group.Wide) (job : Job m u.base xs zs dest b)
    (old : List.Forall₂ (LeafAt hs ranks d (RecordFields.heap e m)) (xs.map Group.Cell.value) bs) :
    Queue hs ranks ((xs++zs).map Group.Cell.addr++[b]).toFinset d (RecordFields.heap e u.heap) xs bs := by
  apply preparing job.buffer.line (wider _ job.buffer) old
  · rw [RecordFields.keys]
    exact Finset.disjoint_left.mpr (fun i hi => job.buffer.outside i (List.mem_toFinset.mp hi))
  · rw [RecordFields.keys]
    intro i hi
    rcases List.mem_append.mp (List.mem_toFinset.mp hi) with h|h
    · exact job.buffer.line.live i h
    · obtain rfl := List.mem_singleton.mp h
      exact Finmap.mem_of_lookup_eq_some job.buffer.hole


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
