module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowBorn
public import DCH.Hull.ChartSlotOwnerPinSoloShort
import Mathlib.Tactic

/-! Identify the actual journal patch and bound its scan by six chunk widths plus the report. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical
open Buckets.PairPage (mask mask_keep)
open Buckets.Stream (Input)
namespace Window
variable {A : Finset ℕ} {m k frame : Rows 6} {c : Config} {fb : Row} {p : Point}
  {ps xs ys tail_ : List Point} {prev : Option Point} {h : ℕ}
  {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}

open Outer Catalog ChainTree JoinDelete
variable {S : Finset Point} {s : Catalog.Tree} {base : ℕ}

/-- Every local patch reuses the same packing rule as the stream writer,
including the case in which deletion empties the window. -/
theorem window_layout (s : Catalog.Tree) (base h : ℕ) (pos : 0<h) (p : Point) (fresh : List Point) :
    let z := (Catalog.update s base h p fresh).ret
    z.born.map Piece.points=packList h (z.born.flatMap Piece.points) := by
  have made (ps : List Point) :
      let cs := pieces base (packList h ps)
      cs.map Piece.points=packList h (cs.flatMap Piece.points) := by
    obtain ⟨flat,fit⟩ := packList_spec h pos ps
    obtain ⟨eq,_⟩ := pieces_spec base (packList h ps)
      (fun c hit => List.ne_nil_of_length_pos (fit c hit).1)
    change _=packList h ((pieces base (packList h ps)).map Piece.points).flatten
    rw [eq,flat]
  simp only [Catalog.update]
  split
  · rfl
  · exact made _

structure PatchAt (S : Finset Point) (p : Point) (h : ℕ) (z : Catalog.Patch)
    (before after : List Point) : Prop where
  source : UpperChain S=before++z.retired.flatMap Piece.points++after
  result : UpperChain (S.erase p)=before++z.born.flatMap Piece.points++after
  left : z.left=before.getLast?
  right : z.right=after.head?
  repacked : z.born.map Piece.points=packList h (z.born.flatMap Piece.points)
  retired : lineCount z.retired≤6*h
  fresh : lineCount z.born≤6*h+(newlyVisible S (S.erase p)).length

theorem patchAt (valid : Represents s S h) (pos : 0<h) (visible : p∈UpperChain S) (base : ℕ) :
    ∃l r,PatchAt S p h (Catalog.update s base h p (newlyVisible S (S.erase p))).ret l r := by
  let z := (Catalog.update s base h p (newlyVisible S (S.erase p))).ret
  obtain ⟨rep,⟨l,r,bef,aft,left,right,_⟩,few,_⟩ :=
    update_complete s S h base pos valid p visible _ rfl
  have old : (sequence s).flatMap Piece.points=UpperChain S := valid.1
  have current : (sequence z.tree).flatMap Piece.points=UpperChain (S.erase p) := rep.1
  have bounded : lineCount z.retired≤6*h := by
    apply (packed_lines h z.retired ?_).trans
    · exact (Nat.mul_le_mul_left (2*h) few).trans (by omega)
    intro a hit
    have mem : a∈sequence s := by rw [bef];exact List.mem_append_left _ (List.mem_append_right _ hit)
    exact (valid.2 a.points (List.mem_map_of_mem mem)).2.1
  change sequence z.tree=l++z.born++r at aft
  rw [bef,List.flatMap_append,List.flatMap_append] at old
  rw [aft,List.flatMap_append,List.flatMap_append] at current
  refine ⟨_,_,old.symm,current.symm,left,right,window_layout _ _ _ pos _ _,bounded,?_⟩
  have removal : Removal (fun _ => true) S (S.erase p) p :=
    ⟨Finset.erase_subset _ _,Finset.notMem_erase _ _,fun _ h ne _ => Finset.mem_erase.mpr ⟨ne,h⟩⟩
  obtain ⟨a,b,split_⟩ := List.append_of_mem visible
  have x := congrArg List.length (old.trans split_)
  have y := congrArg List.length (current.trans (removal.splice split_))
  simp only [List.length_append,List.length_cons] at x y
  change (z.born.flatMap Piece.points).length≤_
  change (z.retired.flatMap Piece.points).length≤_ at bounded
  dsimp only [z] at *
  omega

end Window
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
