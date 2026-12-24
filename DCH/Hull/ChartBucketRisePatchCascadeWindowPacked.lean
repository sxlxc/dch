module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRegion
import Mathlib.Tactic

/-! Recover both six-field threads and chunk tags from the actual owner, incidence and primary rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

theorem lift_backward (ok : Layout book w frame s) (packed_ : Packed H w mate)
    (path : Links H 8 is head_) : backward s.heap is head_ := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨v,rd,high⟩ := Option.map_eq_some_iff.mp path.1
    obtain ⟨⟨x,low,lower⟩,⟨y,hit,upper⟩⟩ := packed_.at_ _ _ rd
    exact ⟨⟨_,_,_,ok.saved low,lower 4,ok.saved hit,(upper 4).trans high⟩,ih path.2⟩

theorem lift_forward (ok : Layout book w frame s) (packed_ : Packed H w mate)
    (path : Links H 1 is head_) : forward s.heap is head_ := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨v,rd,adj⟩ := Option.map_eq_some_iff.mp path.1
    obtain ⟨x,low,lower⟩ := (packed_.at_ _ _ rd).low
    exact ⟨⟨_,_,rfl,ok.saved low,(lower 1).trans adj⟩,ih path.2⟩

theorem bases (chain : Merger.Physical.Chain H 1 cs) (hit : cell∈cs) :
    ∃v,H.lookup cell.addr=some v ∧ v 0=.ptr cell.base := by
  induction cs with
  | nil => cases hit
  | cons a as ih =>
    rcases List.mem_cons.mp hit with rfl|mem
    · obtain ⟨row,rd,base,_⟩ := chain
      exact ⟨_,rd,base⟩
    exact ih chain.tail mem

theorem tag_at (ok : Layout book w frame s) (packed_ : Packed H w mate)
    (v : Primary.Root d H S root) (hit : cell∈v.cells)
    (point : Paired c H w mate d cell.point)
    (line : Origin c g frame cell.point)
    (marker : ∃r,book.lookup (g cell.point)=some r ∧ r 3=tag) :
    Tag s.heap cell.addr tag := by
  obtain ⟨v₀,rd₀,first⟩ := bases v.thread.cells hit
  obtain ⟨lo,low,fields⟩ := (packed_.at_ _ _ rd₀).low
  obtain ⟨_,base,i,rd,link,⟨_,card,at_,_,_,_,to_⟩,_⟩ := point
  obtain ⟨descr,here,ref⟩ := line
  obtain ⟨owner,read,eq⟩ := marker
  have origin : lo 0=.ptr (d.base cell.point) :=
    (fields 0).trans (first.trans (congrArg Word.ptr (v.hull.handles _ hit)))
  exact ⟨_,_,_,_,_,_,_,_,_,ok.saved low,origin,ok.saved rd,link,ok.saved at_,to_,
    ok.resident here,ref,ok.lookup read,eq⟩

def address (g : Point → ℕ) (book : Rows 6) (p : Point) :=
  match book.lookup (g p) with
  | some row => match row 1 with
    | .ptr i => i
    | _ => 0
  | none => 0

theorem location (rd : ∃row,book.lookup (g cell.point)=some row ∧ row 1=.ptr cell.addr) :
    address g book cell.point=cell.addr := by
  obtain ⟨row,hit,ptr⟩ := rd
  simp [address,hit,ptr]

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
