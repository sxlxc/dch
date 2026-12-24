module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowAddress
import Mathlib.Tactic

/-! Recover both exterior-sensitive source alternatives directly from the edited shell thread. -/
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

open Writer.Window (PatchAt CursorAt)
open Buckets.PairPage (mask)
open JoinDelete (newlyVisible)
open Buckets.Packet (LineStack)
open Kinetic.Tournament
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {D : ℕ → ℕ} {V : Type} {hp : VerticalHeap V D} {j : ℕ}
  {v : Tagged hs hp j} {live : p∈v.data.live} {big : 256≤j}
  {before after_ : List Point} {A : Finset ℕ} {origin : Desk}

open Merger.Physical.SourceSplice (nextAt Links)
variable {m : Rows 6} {loc : Point → ℕ} {H : Rows 9} {mate : ℕ → ℕ}
  {d : JoinDelete.Physical.Directory} {S : Finset Point} {root : Word}
  {cell : Merger.Physical.Cell} {cs : List Merger.Physical.Cell} {is : List ℕ}

variable {db : Slot.Table (epochHeight j)} {ids : List ℕ}
  {z k : Rows 6} {u : Desk}

open SingletonEdit Grove Upward
open Merger.Physical.SourceSplice (Thread)
open Solo (PlacedReport original_node changed after_chain return_card LinkedRoot Unmoved)
variable {nextMate : ℕ → ℕ} {node : ℕ} {K : Rows 9} {b : Rows 6}
  {X : List Merger.Physical.Cell}

variable {evidence : Prop} {ρ : Word}

theorem Routed.cursor
    (route : Routed v p big live c d db ids m b w H mate fb g book frame s evidence)
    (ptr : s.reg 1=.ptr node)
    (receipt : Cleanup.Arrival m d p H node (removedLines v p live) s t K)
    (kept : Kept H w mate K z nextMate)
    (dir : Directory c g book frame (v.erase p big live).ret.data.live)
    (written : Written v p live db d K node g book next)
    (links : LinkedRoot K node)
    (packed_ : Packed K z nextMate)
    (patch : PatchAt (removedLines v p live) p (rankBudget j) (update v p live) before after_)
    {a : Work} (start : a.reg 8=priorPtr v p live g book)
    (head : Writer.PointsOn (packedRows K nextMate) c z (a.reg 5) (Solo.changed v p big live)) :
    CursorAt (packedRows K nextMate) c z a ((update v p live).born.flatMap Piece.points++after_)
      (update v p live).left := by
  unfold priorPtr at start
  rw [patch.left] at start ⊢
  cases h : before.getLast? with
  | none =>
    rw [h] at start
    obtain rfl := List.getLast?_eq_none_iff.mp h
    rw [after_chain,patch.result,List.nil_append] at head
    exact ⟨start,head⟩
  | some q =>
    rw [h] at start
    obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp h
    obtain ⟨left,xs,right,ct,hull,_⟩ := receipt.output.stored
    let r : Primary.Root d K ((removedLines v p live).erase p) (.ptr node) :=
      ⟨node,left++xs++right,rfl,ct.chain,hull,ct.count,links _ ct.chain⟩
    have pins : PinnedAt g next r := by
      intro y hy
      obtain ⟨row,rd,_,pin⟩ := route.placed ptr receipt dir written ct.chain y hy
      exact ⟨row,rd,pin⟩
    have eq : UpperChain ((removedLines v p live).erase p)=
        l++(q::((update v p live).born.flatMap Piece.points++after_)) := by
      simp only [patch.result,List.append_assoc,List.cons_append,List.nil_append]
    have addr := previous_address written dir (q:=q) (by rw [patch.source];simp) (by rw [eq];simp)
    change a.reg 8=.ptr (address g book q) at start
    rw [addr] at start
    rw [CursorAt,start]
    refine suffix packed_ r pins ?_ eq
    intro y hy
    have mem := in_target big hy
    rw [erased_live] at mem
    exact return_card receipt route.ready kept (Finset.mem_erase.mp mem).2

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
