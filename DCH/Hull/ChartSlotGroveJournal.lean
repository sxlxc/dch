module

public import DCH.Hull.ChartSlotOwnerPinSoloPublish
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveLaunch
public import DCH.Hull.ChartSlotGroveCleanRows
import Mathlib.Tactic

/-! Recover the exact counted source for the journal from the root returned by the deletion loop. The metadata cards are read at their pre-edit addresses. -/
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

variable {T₀ : Rows 9} {at_ : At v p live db m fork side}
  {z : Rows 6} {nextMate : ℕ → ℕ}
open Buckets.Packet (LineStack)


open Grove Upward
variable {node n work : ℕ} {x : Merger.Physical.Cell} {trees : List (Finset Point)}
  {u : Desk} {k b : Rows 6} {afterMate : ℕ → ℕ}

theorem count_window (win : Window d p S node (output t K)) :
    Native.Counted d K (t.reg 4) (UpperChain (S.erase p)) := by
  obtain ⟨l,xs,r,ct,hull,_⟩ := win.stored
  have forward : FingerTree.Code.read K node 1=some (Merger.Physical.head (l++xs++r)) := by
    refine ct.chain.forward.1.trans ?_
    cases l++xs++r <;> rfl
  obtain ⟨v,hit,eq⟩ := Option.map_eq_some_iff.mp forward
  have count := ct.count
  change FingerTree.Code.read K node 2=_ at count
  rw [FingerTree.Code.read,hit,Option.map_some] at count
  rw [←hull.points,Native.Counted,List.length_map]
  refine ⟨node,v,win.header,hit,?_,Option.some.inj count⟩
  change v 1=Merger.Physical.head _ at eq
  rw [eq]
  exact stream_of hull.chain hull.handles

theorem after_chain (v : Tagged hs hp j) (p : Point) (big live) :
    changed v p big live=UpperChain ((removedLines v p live).erase p) := by
  unfold changed chain
  rw [erased_target]
  exact congrArg UpperChain ((BlockState.primary hs).erase_set _ _ (target_member v p live))

theorem return_card (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (ok : Lift.Layout c v d db ids s m w H mate (some fb)) (kept : Kept H w mate K z nextMate)
    {q : Point} (mem : q∈v.data.live) : Paired c K z nextMate d q := by
  have old := ok.points q mem
  apply old.grow kept _ rfl
  obtain ⟨row,rd,hx,hy⟩ := old.1
  have fresh := receipt.stable (q:=q) ⟨Option.map_eq_some_iff.mpr ⟨_,rd,hx⟩,
    Option.map_eq_some_iff.mpr ⟨_,rd,hy⟩⟩
  obtain ⟨row',rd',hx'⟩ := Option.map_eq_some_iff.mp fresh.1
  exact ⟨row',rd',hx',by simpa [FingerTree.Code.read,rd'] using fresh.2⟩

theorem return_source (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (ok : Lift.Layout c v d db ids s m w H mate (some fb)) (kept : Kept H w mate K z nextMate)
    (ready : Descent.Ready t K nextMate z frame) (big : 256≤j) :
    Writer.SourceOn (packedRows K nextMate) c z (t.reg 4) (changed v p big live) := by
  have cnt := count_window receipt.output
  rw [←after_chain v p big live] at cnt
  refine Writer.of_counted ready.packed_ cnt ?_
  intro q h
  have mem : q∈(v.erase p big live).ret.data.live := member h
  rw [erased_live] at mem
  exact (return_card receipt ok kept (Finset.mem_erase.mp mem).2).tagged_fixed

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
