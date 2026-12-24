module

public import DCH.Hull.ChartSlotGroveIndexRemount
public import DCH.Hull.ChartSlotPeelShelterRepair
import Mathlib.Tactic

/-! Keep the resident public links across both published caches, recovering the exact visible locators. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)


open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)

theorem LinkedNow.rename (ok : LinkedNow H I loc)
    (equal : ∀p∈I.visible,loc p=name p) :
    LinkedNow H I name := by
  have eq : I.visible.map loc=I.visible.map name := List.map_congr_left equal
  refine ⟨eq ▸ ok.near,?_⟩
  intro p hp
  obtain ⟨prev,rd,rule⟩ := ok.bridges p hp
  refine ⟨prev,?_,rule⟩
  rw [←equal p hp]
  cases prev with
  | none => exact rd
  | some q =>
    have hq : q∈I.visible := mem_upperChain.mpr ((rule q).mp rfl).1.1
    simpa [Merger.Publish.encode,equal q hq] using rd

theorem Online.of_rows {q : Wire.Mounted H J d S T A B i j child leaf root}
    (lk : LinkedNow J (inputsAt false S T) loc) (hk : LinkedNow J (side (S∪T)) name)
    (low : ∀x∈q.fork.lower,Wire.word J x.addr 3=some (.ptr (loc x.point)))
    (high : ∀x∈q.fork.upper,Wire.word J x.addr 3=some (.ptr (name x.point))) :
    Online q := by
  refine ⟨lk.rename ?_,hk.rename ?_⟩
  · intro x hx
    rw [JoinDelete.inputsAt_visible,←q.fork.lowerHull.points] at hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact Word.ptr.inj (Option.some.inj ((low z hz).symm.trans (q.location_low hz).handleAt))
  intro x hx
  rw [SingletonEdit.Upper.visible,←q.fork.upperHull.points] at hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  exact Word.ptr.inj (Option.some.inj ((high z hz).symm.trans (q.location_high hz).handleAt))

variable {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
  (res : Resolved v w s u skipped) (put : Patched v w s u t X Y lo up pre post lhs rhs K)
  (scan : Scanned t.heap c.heap (X++Y))

include res put scan

theorem remounted_online {D : Rows 9} (prior : Extends D s.heap)
    (away : ∀i∈v.pair.issued.ownedRows,i∉D.keys)
    (low : Lower v s a skipped loc) (heap : b.heap=a.heap)
    (high : Upper v b u name) (carry : Carry v w (a.reg 0) u)
    (shape : Operands d left_ right_ (Left v Z) (Right v Z))
    (active : ∀x∈pair v.leftCells v.rightCells v.side,x.point≠p → x∈Z)
    (links : ReturnLinks.Paired c.heap X Y v.child v.root)
    (below : Below c.heap (Left v Z) (Right v Z) X)
    (saved : Caches v s.heap c.heap X Y (Left v Z) (Right v Z) P Q U V loc name)
    (scratch : Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
      Wire.word c.heap v.root 7=Wire.word H v.root 7) :
    ∃q : Wire.Mounted D c.heap d left_ right_ (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧ Online q ∧
      q.fork.lower=pre++X++post ∧ q.fork.upper=lhs++Y++rhs ∧
      ∀i∈q.fork.ownedRows,i∈s.heap.keys → i∈v.pair.issued.ownedRows := by
  obtain ⟨q,index,lhs_,rhs_,origin⟩ :=
    remounted res put scan prior away low heap high carry shape active links below saved scratch
  have eq : left_∪right_=v.lines.erase p := Finset.erase_union_distrib .. |>.symm
  have top : LinkedNow c.heap (side (v.lines.erase p)) name :=
    ⟨saved.high.1.neighbors,saved.high.1.bridges⟩
  rw [←eq] at top
  obtain ⟨first,second⟩ := slot_handles res put scan low heap high carry
  refine ⟨q,index,?_,lhs_,rhs_,origin⟩
  exact Online.of_rows ⟨saved.low.1.neighbors,saved.low.1.bridges⟩ top
    (by rw [lhs_];exact first) (by rw [rhs_];exact second)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
