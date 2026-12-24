module

public import DCH.Hull.ChartSlotDelayedCascade
import Mathlib.Tactic

/-! A queue descriptor refers to a linked list of old inputs and
the computed output root. Transfer the entire report to the names
used by the six-field allocator. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends Cell)
open Outer (Block)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {w z : Word} {H K : Rows 9} {g : Names} {event : Outer.Birth rep}
  {events : List (Outer.Birth rep)} {b : Block rep} {bs : List (Block rep)}

def directory (g : Names) (d : JoinDelete.Physical.Directory) : JoinDelete.Physical.Directory :=
  ⟨g ∘ d.base,g ∘ d.leaf,fun p => (d.top p).map g⟩

theorem points_to (e : Embeds g ∅ H K) (data_ : PointsTo d H w b) :
    PointsTo (directory g d) K (word g w) b := by
  obtain ⟨present,⟨q⟩⟩ := data_
  refine ⟨present,g q.node,q.cells.map (moved g),congrArg (word g) q.handle,
    renamed_thread e q.thread,⟨renamed_chain e q.hull.chain,?_,?_⟩,?_,renamed_paths e q.vertical⟩
  · rw [List.map_map];exact q.hull.points
  · intro c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact congrArg g (q.hull.handles _ hv)
  · rw [List.length_map];exact renamed_read e q.count

theorem moved_rank (e : Embeds g ∅ H K) (data_ : Group.Native.Rank d H w bs) :
    Group.Native.Rank (directory g d) K (word g w) bs := by
  induction bs generalizing w with
  | nil => change w=.nil at data_;subst w;rfl
  | cons b bs ih =>
    obtain ⟨i,row,rfl,hit,value,rest⟩ := data_
    exact ⟨g i,_,rfl,e.localRow _ _ hit,points_to e value,ih rest⟩

theorem moved_item (e : Embeds g ∅ H K) (data_ : ItemAt hs d H event w z) :
    ItemAt hs (directory g d) K event (word g w) (word g z) := by
  obtain ⟨i,hdr,src,dest,first,b,bs,rfl,hit,inputs,start,rest,result⟩ := data_.stored
  have rd := e.localRow _ _ hit
  have same : HeapFrame.row g (Group.Native.entry w hdr src dest first)=
      Group.Native.entry (word g w) (word g hdr) (word g src) (word g dest) (word g first) := by
    funext i;fin_cases i <;> rfl
  rw [same] at rd
  exact ⟨data_.proper,g i,word g hdr,word g src,word g dest,word g first,b,bs,rfl,rd,inputs,
    points_to e start,moved_rank e rest,points_to e result⟩

theorem moved_reports (e : Embeds g ∅ H K) (data_ : Reports hs d H w events z) :
    Reports hs (directory g d) K (word g w) events (word g z) := by
  induction data_ with
  | done => exact .done _
  | more a _ ih => exact .more (moved_item e a) ih

theorem live_fixed (ok : Live H w) (fixed : ∀i∈H.keys,g i=i) : word g w=w := by
  cases w with
  | nil | scalar _ => rfl
  | ptr a => rw [word,fixed a (ok _ rfl)]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
