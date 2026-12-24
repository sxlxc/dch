module

public import DCH.Hull.ChartSlotGrovePortalTag
import Mathlib.Tactic

/-! Transfer the fields read when following a path in an unaffected tree. Scratch field six may differ throughout. -/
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


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

open Merger.Physical (Base)
open JoinDelete.Physical.JoinVisibility (HullList)
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SourceSplice (Extends.read)

variable (clean : Clear H K S) (hull : HullList d H S X)

include clean hull in
theorem Clear.cell (hx : x∈X) (f : Fin 9) (ne : f≠6) :
    Wire.word K x.addr f=Wire.word H x.addr f :=
  clean.same _ (in_hull hull hx) _ (.inl (chain_payload hull.chain hx)) _ ne

include clean hull in
theorem Clear.header (th : Thread H node X) (count : Wire.word H node 2=some (.scalar X.length))
    (hx : x∈X) (f : Fin 9) (ne : f≠6) :
    Wire.word K node f=Wire.word H node f := by
  obtain ⟨y,hy,marked⟩ := TaggedRow.header th count hx
  exact clean.same _ (in_hull hull hy) _ marked _ ne

include clean hull in
theorem Clear.here (hx : x∈X) (old : Occurrence H x.base node x.addr) :
    Occurrence K x.base node x.addr := by
  obtain ⟨r,rd,xx,_⟩ := clean.point x (Merger.Physical.SourceSplice.Chain.hasPayload hull.chain hx).2
  obtain ⟨v,next,ptr⟩ := old.next
  have keep := clean.cell hull hx
  exact ⟨⟨_,Option.map_eq_some_iff.mpr ⟨r,rd,xx⟩⟩,(keep 0 (by decide)).trans old.payload,
    ⟨_,(keep 1 (by decide)).trans next,ptr⟩,(keep 2 (by decide)).trans old.level⟩

include clean hull in
theorem Clear.top (th : Thread H node X) (count : Wire.word H node 2=some (.scalar X.length))
    (own : ∀x∈X,Wire.word H x.addr 2=some (.ptr node)) (hx : x∈X) :
    Ancestor K node := by
  have keep := clean.header hull th count hx
  refine ⟨?_,_,(keep 2 (by decide)).trans count⟩
  cases X with
  | nil => cases hx
  | cons y ys =>
    exact ⟨y.addr,y.base,(keep 1 (by decide)).trans (Wire.thread_head th),
      clean.here hull List.mem_cons_self (Wire.current th.cells own List.mem_cons_self)⟩

include clean hull in
theorem Clear.portal {dir loc : ℕ} (hx : x∈X)
    (th : Thread H node X) (count : Wire.word H node 2=some (.scalar X.length))
    (issued : Wire.Published H x.point node x.addr loc dir)
    (side : Bool) (edge : Wire.word H node (if side then 4 else 3)=some (.ptr child)) :
    Portal K node x.addr child := by
  have frame := clean.header hull th count hx
  have handle := clean.same _ (in_hull hull hx) loc (.inl issued.name)
  obtain ⟨base,addr,xx,yy⟩ := issued.name
  obtain ⟨r,rd,a⟩ := Option.map_eq_some_iff.mp xx
  have old : Base H ⟨0,base,x.point⟩ := ⟨r,rd,a,by simpa [Wire.word,FingerTree.Code.read,rd] using yy⟩
  obtain ⟨u,lk,b,_⟩ := clean.point _ old
  exact ⟨loc,dir,base,x.point.1,side,(clean.cell hull hx 3 (by decide)).trans issued.handleAt,
    (frame 0 (by decide)).trans issued.directory,(handle 8 (by decide)).trans issued.parent,
    (handle 0 (by decide)).trans addr,Option.map_eq_some_iff.mpr ⟨_,lk,b⟩,
    (frame _ (by cases side <;> decide)).trans edge⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
