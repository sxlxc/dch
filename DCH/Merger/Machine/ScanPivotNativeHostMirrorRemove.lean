module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorEntry
import Mathlib.Tactic

/-! The actual old-source PM Remove builds all four bypass banks in place from the relocated carrier. At most four records are fresh. The budget also covers a pivot with no incident crossing. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

local notation "end_" => (rimStop c d)
local notation "rim_" => (rimSide c d)
local notation "peer_" => (ρ ∘ peer c v₀ d)
local notation "base_" => (ρ ∘ source c v₀ d)
local notation "shell_" => (shell w.heap d loc)
local notation "file_" => (File.mk shell_ peer_ base_ loc link_)

local notation "codeNext_" => (out.state.core.raw.store.source.heap)
local notation "next_" => (address c out.state (I.replace d p L))
local notation "oldLink_" => (ρ ∘ address c v₀ I)
local notation "newLink_" => (ρ ∘ address c out.state (I.replace d p L))
local notation "freshName_" => (Tie.Book.extend v₀.book.next name (I.report (I.replace d p L)))

variable {raw : CallResult (Bordered.State c.inner)}
local notation "raw_" => Operations.replace (Bordered.ops c.inner) v₀.core.raw d (ref_ p) (L.map (c.code.cell ∅ d))

variable {P₀ : Routine 10 9} {K work peak : ℕ} {m₀ : Local}

namespace Mirror
open HeapFrame (Names)
variable {φ : Names}

open BridgeCode.Capture
variable {chains : Bool → List Cell} {room : Point → Bool → ℕ} {slots : Bool → Point → Bool → Option ℕ}
variable {W : SourceImage I} {entry after : Mem}

structure Marks (W : SourceImage I) (φ : Names) (d : Bool) (p : Point)
    (L : List Point) (xs : List Cell) where
  g : Guards (sides φ (strands W) d) I.visible p
  edit : SpliceView
  seed : SeedPacket (I.side d).toFinset (I.side (!d)).toFinset edit.old
  ids : List ℕ
  bank : Bool → List BridgeCode.Saved
  point : edit.old=p
  packet : edit.fresh=L
  valid : edit.Valid (I.side d).toFinset ((I.replace d p L).side d).toFinset

structure Held (W : SourceImage I) (φ : Names) (d : Bool) (p : Point)
    (L : List Point) (xs : List Cell) (entry after : Mem) (mk : Marks W φ d p L xs) : Prop where
  added : Allocated entry.heap after.heap mk.ids
  count : mk.ids.length≤4
  rows : ∀a,SavedRows after a (Capture.patched (sides φ (strands W)) d mk.g.before xs
    mk.g.after_ a) (mk.bank a)
  pairs : ∀a,savedPairs (mk.bank a)=mk.seed.pairs mk.edit d a
  used : ∀a,∀e∈mk.bank a,e.row∈mk.ids
  shell : after.reg 0=.ptr mk.g.old.addr
  before : after.reg 1=BridgeCode.name (mk.g.left.map (readAt φ W)).getLast?
  next : after.reg 3=BridgeCode.name (mk.g.right.map (readAt φ W)).head?
  prevCell : after.reg 7=BridgeCode.word mk.g.before.getLast?
  nextCell : after.reg 8=BridgeCode.word mk.g.after_.head?
  input : after.reg 29=entry.reg 1
  lost : after.reg 50=BridgeCode.name (incidences φ W.slots d p false)
  lost' : after.reg 51=BridgeCode.name (incidences φ W.slots d p true)
  room : after.reg 49=.ptr (roomsAt φ W p true)
  all : (Capture.bankIds mk.bank).Perm mk.ids
  desc : ∀g,after.reg (Capture.reg g)=Capture.slot
    (Capture.descriptor ((atlas φ W.atlas).data p g) (roomsAt φ W p g))

theorem remove (old : Entry W φ entry.heap) (arg : entry.reg 0=.ptr (readAt φ W p))
    (edit : LegalReplace I d p L) (gone : p∉L) (xs : List Cell) :
    ∃t mk,(startRemove d).Runs entry t (22+Capture.removeCost d) (entry.size+4) ∧
      Held W φ d p L xs entry t mk := by
  obtain ⟨g,v,P,t,ids,bank,point_,fresh,valid,run,rest⟩ :=
    start_remove_runs old.ok edit gone entry _ _ old.live _ old.owner old.chain _ _
      old.mixed _ old.lost arg xs
  let mk : Marks W φ d p L xs := ⟨g,v,P,ids,bank,point_,fresh,valid⟩
  obtain ⟨ad,cnt,rows,pairs,used,sh,lo,hi,x,y,input,a,b,room_,all_,desc⟩ := rest
  exact ⟨t,mk,run,ad,cnt,rows,pairs,used,sh,lo,hi,x,y,input,a,b,room_,all_,desc⟩

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
