module

public import DCH.Hull.ChartSlotGroveOperandAccess
public import DCH.Merger.Machine.ScanPivotNativeCreate
import Mathlib.Tactic

/-! A vertical pass over the exact transferred packet preserves the private merger, field-three locators, and caller frame. -/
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

theorem changed_base (scan : Scanned H K X) (old : Base H x) : Base K x :=
  base_copy old (fun _ good => scan.2.2 x.base _ (by omega) (by omega))

theorem changed (low : Lower v s t skipped loc) (part : Piece d t.heap report_ (t.reg 0) X loc)
    (scan : Scanned t.heap u.heap X) (saved : Saved t u) (head_ : u.reg 0=t.reg 0) :
    Lower v s u skipped loc := by
  have size : u.size=t.size := congrArg Finset.card scan.1
  have space (i) (hi : i∈s.heap.keys) (off : i∉v.pair.fork.lowerCache.rows) :
      u.heap.lookup i=t.heap.lookup i := by
    apply scan.2.1
    exact fun mem => (low.owned X part.front part.chain i mem).elim (fun h => h hi) off
  refine ⟨low.receipt,low.saved.trans saved,fun i hi off => (space i hi off).trans (low.frame _ hi off),
    fun c old => changed_base scan (low.coords c old),size.trans low.size,?_,?_⟩
  · intro Y hd ys i hi
    have names := Compact.same_ids ys (scan.path part.chain) (hd.symm.trans (head_.trans part.front))
    rw [names] at hi;exact low.owned X part.front part.chain i hi
  obtain ⟨z,start,out⟩ := low.outcome
  obtain ⟨P,Q,_,send,impact⟩ := out.resident
  obtain ⟨resident,Y,state,more,front,rows,pts,refs,fresh⟩ := send.contents
  have ids := Compact.same_ids part.chain rows (part.front.symm.trans front)
  have ext : Extends resident u.heap := by
    intro i row rd
    exact (scan.2.1 i (by rw [ids];exact fun hi => fresh i hi (Finmap.mem_of_lookup_eq_some rd))).trans (more _ _ rd)
  have current := Compact.Init.Stored_copy state ext
  refine ⟨z,start,?_,out.stable,current.1.valid,?_,
    ⟨P,Q,current,
      ⟨resident,Y,state,ext,head_.trans front,scan.path rows,pts,?_,fresh⟩,impact⟩,
    fun c base => changed_base scan (out.coords c base),?_,?_⟩
  · exact size.trans out.size
  · rw [List.map_map]
    exact List.map_congr_left fun q hq => current.1.valid q (List.mem_filter.mp hq).1
  · exact fun y hy => ⟨(refs y hy).1,(scan.2.2 _ 3 (by decide) (by decide)).trans (refs y hy).2⟩
  · intro i hi f hf z_ rd
    have inside : i∈resident.keys := by
      obtain ⟨_,index⟩ := state.1.index
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl
      · exact read_live index.roots.leftHeader
      · exact read_live index.roots.leftSource.forward.1
      · exact read_live index.roots.rightSource.forward.1
    have free : i∉X.map Merger.Physical.Cell.addr := by rw [ids];exact fun h => fresh i h inside
    change FingerTree.Code.read u.heap i f=some z_
    rw [FingerTree.Code.read,scan.2.1 _ free]
    exact out.headers i hi f hf z_ rd
  · intro i hi off
    have live : i∈s.heap.keys := by
      rw [start] at hi
      simpa [Merger.Physical.BridgeCode.publicFields] using hi
    exact (space i live off).trans (out.frame i hi off)

end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
