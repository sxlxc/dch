module

public import DCH.Hull.ChartSlotOwnerPinSoloPinned
import Mathlib.Tactic

/-! A single nonempty old chunk is the entire focus window. Show that the physical publication is precisely the tagged delete journal, including all new chunks. -/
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

open JoinDelete (newlyVisible Removal)
open ChainTree (sequence)

theorem single_chunk {tree : Catalog.Tree} (valid : Represents tree S h)
    (seen : p∈UpperChain S) (small : (UpperChain S).length<2*h) :
    ∃a,sequence tree=[a] ∧ a.points=UpperChain S := by
  have flat : (sequence tree).flatMap Piece.points=UpperChain S := valid.1
  have good := valid.2
  unfold WellPacked Catalog.content at good
  cases eq : sequence tree with
  | nil =>
    rw [←flat,eq] at seen;cases seen
  | cons a tail =>
    rw [eq] at flat good
    cases tail with
    | nil => exact ⟨a,rfl,by simpa using flat⟩
    | cons b tl =>
      have one := (good a.points (by simp)).2.2.resolve_right (by simp)
      have two := (good b.points (by simp)).2.2.resolve_right (by simp)
      rw [←flat,List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append] at small
      omega

theorem patch_whole {tree : Catalog.Tree} (valid : Represents tree S h)
    (seen : p∈UpperChain S) (small : (UpperChain S).length<2*h) (pos : 0<h) (base : ℕ) :
    let z := (Catalog.update tree base h p (newlyVisible S (S.erase p))).ret
    z.retired.flatMap Piece.points=UpperChain S ∧ z.left=none ∧ z.right=none ∧
      z.born.map Piece.points=packList h (UpperChain (S.erase p)) := by
  obtain ⟨a,single,pts⟩ := single_chunk valid seen small
  have flat : (sequence tree).flatMap Piece.points=UpperChain S := valid.1
  have sorted : ((sequence tree).flatMap Piece.points).Pairwise (fun x y => x.1<y.1) :=
    flat ▸ upperChain_increasing S
  have hit := focus_hit (s:=tree) (c:=a) (L:=[]) (R:=[]) (by exact single)
    (show p∈a.points by rw [pts];exact seen) sorted
  have removal : Removal (fun _ => true) S (S.erase p) p :=
    ⟨Finset.erase_subset _ _,Finset.notMem_erase _ _,fun _ h ne _ => Finset.mem_erase.mpr ⟨ne,h⟩⟩
  have changed : Merger.splice p (newlyVisible S (S.erase p)) a.points=UpperChain (S.erase p) := by
    obtain ⟨l,r,split_⟩ := List.append_of_mem seen
    have nd := (upperChain_increasing S).imp (fun lt e => lt.ne (congrArg Prod.fst e))
    rw [split_] at nd
    have no : p∉l := fun hp => (List.nodup_append.mp nd).2.2 p hp p List.mem_cons_self rfl
    rw [pts,split_,Merger.splice_at _ _ _ _ no,removal.splice split_]
  have part := packList_spec h pos (UpperChain (S.erase p))
  have made := (pieces_spec base _ (fun c hc => List.ne_nil_of_length_pos (part.2 c hc).1)).1
  simp only [Catalog.update,hit,fragment,optPoints,Option.toList_none,List.getLast?_nil,
    List.head?_nil,List.flatMap_nil,List.append_nil,List.nil_append,List.flatMap_cons,changed]
  exact ⟨pts,rfl,rfl,made⟩

def Short (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :=
  (UpperChain (removedLines v p live)).length<2*rankBudget j

def prior (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :=
  chain v (Slot.target v p live)

def changed (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live) :=
  chain (v.erase p big live).ret (Slot.target v p live)

theorem short_journal (v : Tagged hs hp j) (p : Point) (big live)
    (seen : Visible v p live) (small : Short v p live) :
    (Journal.emitErase v p big live).journal.ret=
      [.publish ((prior v p live).map v.book.tag)
        (Writer.reports (rankBudget j) (changed v p big live)), .erase (v.book.tag p)] := by
  let z := (localPatch v p live).ret
  have h : z.retired.flatMap Piece.points=prior v p live ∧ z.left=none ∧ z.right=none ∧
      z.born.map Piece.points=packList (rankBudget j) (UpperChain ((removedLines v p live).erase p)) :=
    patch_whole (v.data.frame.valid (Slot.target v p live)) seen small
      (Nat.add_pos_left (by decide) _) _
  have gone : z.retired.flatMap (fun x => x.points.map v.book.tag)=(prior v p live).map v.book.tag := by
    rw [←h.1,List.map_flatMap]
  have after_ : changed v p big live=UpperChain ((removedLines v p live).erase p) := by
    unfold changed chain
    rw [erased_target];exact congrArg UpperChain ((BlockState.primary hs).erase_set _ _ (target_member v p live))
  rw [visible_journal v p big live seen]
  change [Sentinels.Symbolic.Call.publish (z.retired.flatMap (fun x => x.points.map v.book.tag))
    (buildSymbolic z.left z.right z.born).ret,.erase (v.book.tag p)]=_
  rw [gone,h.2.1,h.2.2.1,buildSymbolic,h.2.2.2,after_]
  rfl

end Solo

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
