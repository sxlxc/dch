module

public import DCH.Hull.ChartSlotOwnerPinSoloBorn
import Mathlib.Tactic

/-! From a sibling root and an input point through the physical singleton, two mergers and their first costed Replace call. -/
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

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit

namespace Solo

variable {fb : Fallback} {archive : Rows 6} {t : Desk} {big : 256≤j} {live : p∈v.data.live}
  {J K : Rows 9} {l r child leaf_ root : ℕ} {side : Bool}
  {S T : Finset Point} {A B : List Merger.Physical.Cell} {fork : Wire.Mounted J H d S T A B l r child leaf_ root}


variable {a b : BlockState.Store rep} {v₁ v₂ : Word} {mass : Rows 6} {first : Word}


set_option maxRecDepth 4096 in
/-- No merger or singleton receipt is assumed here. The input is the existing
block, the two coordinates and the block pointer. The time includes the initial
credit for the next singleton-side replacement. -/
theorem buildPair_runs (hs : Merger.Spec op rep φ C) (s : Host 24) (side : Bool)
    (start : Start s m frame H mate)
    (old : Root d H b.lines v₁) (live : Present b) (other : b.lines.Nonempty) (outside : p∉b.lines)
    (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) (rhs : s.reg 10=v₁) :
    let new_ := ((BlockState.primary hs).singleton p).ret
    let a₁ := if side then b else new_
    let a₂ := if side then new_ else b
    let z := (BlockState.primary hs).join a₁ a₂
    let cost := 948*z.time+225
    ∃t k K next J l base occ,
      (buildPair side).Runs s t cost (s.size+6+6*z.time) ∧
      cost+Join.potential (inputsAt false a₁.lines a₂.lines) ≤ 1494*z.time+225 ∧
      Extends H J ∧ base∉H ∧ JoinDelete.Physical.Singleton.Ready J l base occ p ∧
      Kept H m mate K k next ∧
      Installed t frame J (withLeaf d p l base occ) a₁.lines a₂.lines p side K k next := by
  obtain ⟨u,q,J,μ,l,base,occ,first_,mid_,hold,more,fresh,leaf,top,_,_,same⟩ :=
    packed_leaf s p x y start
  obtain ⟨t,k,K,next,run,paid,kept,issued⟩ := fresh_bind hs u side mid_ old live other outside
    more start.ready.1 fresh leaf top ((same 10 (by unfold RankPorts;decide)).trans rhs)
  have space := first_.output_size
  refine ⟨t,k,K,next,J,l,base,occ,(Routine.seq_runs 0 first_ run).mono ?_ ?_,?_,
    more,fresh,leaf,hold.trans kept,issued⟩ <;> omega


end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
