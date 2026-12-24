module

public import DCH.Hull.ChartSlotPublishPrimary
import Mathlib.Tactic

/-! Initialize the primary representation and retain it when the ticket book grows and old incidence descriptors keep their addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}

variable {g : Rows 6} {K : Rows 9} {next : ℕ → ℕ} {s t : Desk}

variable {r : Option FallbackRow} {c' : Config}

theorem Layout.empty (hs : Merger.Spec op rep φ C) (hp : VerticalHeap V D) (j : ℕ)
    (d : JoinDelete.Physical.Directory) (s : Desk) (c : Config)
    (level : Header.Level (s.reg 5) j) (empty : handles (ports s)=vacant (s.reg 5))
    (nil : s.reg 35=.nil) :
    Layout c (Tagged.init hs hp j).ret d (Slot.Table.empty _) [] s ∅ ∅ ∅ (fun _ => 0) none := by
  refine ⟨?_,⟨rfl,rfl,nil⟩,?_⟩
  · rw [empty]
    exact empty_waiting hs hp j d _ level
  · intro q hq
    change q∈(∅ : Finset Point) at hq
    exact (Finset.notMem_empty _ hq).elim

theorem Layout.retag (ok : Layout c v d db ids s m w H mate r)
    (tag : ∀q∈v.data.live,c'.tag q=c.tag q)
    (old : ∀i,c.line i → c'.line i ∧
      c'.registry.nodes.address (.line i)=c.registry.nodes.address (.line i))
    (same : handles (ports t)=handles (ports s))
    (top : t.reg 35=s.reg 35) (bot : t.reg 36=s.reg 36) : Layout c' v d db ids t m w H mate r := by
  refine ⟨same.symm ▸ ok.ranks,?_,?_⟩
  · cases r with
    | none =>
      obtain ⟨empty,absent,nil⟩ := ok.cuts
      exact ⟨empty,absent,top.trans nil⟩
    | some r =>
      obtain ⟨g,fixed,ends⟩ := ok.cuts
      exact ⟨g,fixed,ends.change top bot⟩
  · intro q hq
    have at_ := ok.points q hq
    have active : c.line (c.tag q) := by
      obtain ⟨_,_,_,_,_,data,_⟩ := at_
      exact data.active
    obtain ⟨on_,ptr⟩ := old _ active
    apply at_.retag
    · rw [tag q hq];exact on_
    · simp only [exponent,IntervalTree.Sentinels.Symbolic.RecordKeys.Row.ofPoint,
        IntervalTree.Sentinels.Symbolic.powers,tag q hq]
    · rw [incidence,incidence,tag q hq,ptr]

theorem live_tickets (v : Tagged hs hp j) (q : Point) (mem : q∈v.data.live) :
    q∈v.book.domain := by
  obtain ⟨a,frame,_⟩ := v.data.geom
  apply a.inside
  change q∈a.data.outer.epoch.lines
  rw [frame]
  exact mem

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
