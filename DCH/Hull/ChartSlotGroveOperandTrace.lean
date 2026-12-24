module

public import DCH.Hull.ChartSlotGroveOperandPrepare
import Mathlib.Tactic

/-! Select exact child occurrences with a single forward pass per side and retain these links through the upper Replace. -/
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


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

def Below (H : Rows 9) (A B X : List Vertex) :=
  ∀x∈X,∃d,∃y∈pair A B d,y.point=x.point ∧ Wire.word H x.addr 5=some (.ptr y.addr)

def extra (v : Layer hs ranks d p H) :=
  9*((UpperChain (v.leftBlock.lines.erase p)).length+(UpperChain (v.rightBlock.lines.erase p)).length) +
    30*(packet v.lines p).length+21

theorem traverse_runs (old : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (low : Lower v s t skipped loc) (current : Access v s A B) :
    ∃u X,traverse.Runs t u (extra v) t.size ∧ Lower v s u skipped loc ∧
      Piece d u.heap report_ (u.reg 0) X loc ∧ Below u.heap A B X := by
  obtain ⟨X,part⟩ := lower_piece low
  obtain ⟨a,start,keep,heap,level,origin,ready⟩ := init_runs old passed low (current.call low) part
  obtain ⟨b,go,held,scan,matched⟩ := Wire.walk_runs a ready
  let u := b.put 0 (t.reg 0)
  have cmd : restore.exec b=some u := by
    have arg := (held 10 (by decide)).trans origin
    simp [restore,Script.exec,Atom.exec,Assignment.eval,u,arg]
  have frame : Scanned t.heap u.heap X := heap ▸ scan
  have save : Saved t u := keep.trans ⟨held 12 (by decide),held 13 (by decide),
    held 14 (by decide),held 15 (by decide)⟩
  refine ⟨u,X,(Routine.seq_runs 0 start (Routine.seq_runs 0 go (restore.sound 0 cmd).1)).mono ?_ ?_,
    changed low part frame save rfl,
    ⟨part.front,frame.path part.chain,part.order,part.base,
      fun x hx => (frame.2.2 _ _ (by decide) (by decide)).trans (part.ref x hx)⟩,?_⟩
  · have l := congrArg List.length current.left.points
    have r := congrArg List.length current.right.points
    have x := congrArg List.length part.order
    simp only [List.length_map] at l r x
    change 17+1+((30*X.length+9*(A.length+B.length)+1)+1+1)≤_
    unfold extra
    omega
  · exact max_le le_rfl (max_le start.output_size (go.output_size.trans start.output_size))
  intro x hx
  obtain ⟨d,_,y,hy,pt,link⟩ := (matched _ hx).1
  exact ⟨d,y,hy,pt,link⟩

theorem through_upper (old : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (heap : b.heap=t.heap) (high : Upper v b u name)
    (part : Piece d t.heap report_ (t.reg 0) X loc) (links : Below t.heap A B X) :
    Below u.heap A B X := by
  intro x hx
  obtain ⟨e,y,hy,pt,ref⟩ := links x hx
  have hi := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) hx
  have live : x.addr∈b.heap.keys := by rw [heap];exact part.chain.live _ hi
  refine ⟨e,y,hy,pt,?_⟩
  rw [Wire.word,FingerTree.Code.read,high.frame _ live (lower_disjoint old low part hi),heap]
  exact ref

end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
