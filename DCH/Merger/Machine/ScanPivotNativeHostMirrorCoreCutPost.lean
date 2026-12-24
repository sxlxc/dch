module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutFee
import Mathlib.Tactic

/-! Read the resident clipped chain and all three owner candidates using the actual public splice. The old source bank and complete room state are retained. -/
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

local notation "hidden_" => (v₀.core.raw.store.source)
local notation "tip_" => (c.code.top (c.outer.pad I) ∅ p)
local notation "data_" => (L.map (c.code.cell ∅ d))
local notation "bound_" => (φ (address c v₀ I p))

variable {α : Fin 185 → Word} {β : Fin 3 → Word} {P₁ : Routine 192 9}

local notation "al_" => (W.A.map (cell φ))
local notation "br_" => (W.B.map (cell φ))
local notation "home_" => (φ W.root)
local notation "lh_" => (φ W.l)
local notation "rh_" => (φ W.r)
local notation "handles_" => (book φ W)
local notation "inc_" => (incidences φ W.slots)
local notation "pre_" => (roomsAt φ W)

variable {δ : Tie.Dust} {caller : Mem}

namespace Core

open ClippedLookup Overlay ApplyShortcuts SpliceView

local notation "initial_" => List.toFinset (Inputs.side I d)
local notation "fixed_" => List.toFinset (Inputs.side I (!d))
local notation "nextSide_" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
local notation "occupied_" => (footprint home_ lh_ rh_ al_ br_ handles_)
variable {H : Finset Shortcut} {marks : List MarkedVertex}

/-- The private fields for one clip live on the same heap as the visible source. -/
structure Archive (W : SourceImage I) (φ : Names) (h : Storage) (d : Bool)
    (H : Finset Shortcut) (marks : List MarkedVertex) where
  atlas : Atlas I (relocated φ W)
  portal : Portal W φ h atlas
  rep : ApplyShortcuts.Rep (I.side (!d)).toFinset (I.side d).toFinset H marks
  idx : ClippedLookup.Resident h d (I.side d).toFinset H marks (locate (book φ W))
    (footprint (φ W.root) (φ W.l) (φ W.r) (W.A.map (cell φ)) (W.B.map (cell φ)) (book φ W))
  equations : ∀k∈H,Equation h idx.address k
  samples : ∀q∈UpperChain (discretize (I.side d).toFinset H),Sample h (idx.loc q) q

variable {splice : Mem}

structure CutPost (old : Archive W φ h d H marks)
    (post : SplicePost h splice I d p L home_ lh_ rh_ al_ br_ handles_ xs inc_)
    (v : Mem) where
  cursor : ApplyShortcuts.Cursor
  original : cursor.chain=marks
  view : cursor.view L=post.view
  wings : Wings (discretize initial_ H) post.view.lowerColumn post.view.upperColumn
  mid : List Point
  size : v.size=splice.size+5*L.length+mid.length
  center : mid=centerPart (UpperChain (discretize nextSide_ H)) post.view.lowerColumn post.view.upperColumn
  width : mid.length≤3*(L.length+2)
  rep : ApplyShortcuts.Rep fixed_ nextSide_ (retain H (apply cursor L).discard) (apply cursor L).chain
  canonical : UpperChain (discretize nextSide_ (retain H (apply cursor L).discard)) =
    wings.left.reverse++mid++wings.right
  before : Mem
  prepared : Prepared post pre_ old.atlas before
  input : WindowInput before d (post.chain d) (apply cursor L).chain (cursor.owners L).candidates old.idx.address
    (word post.guards.before.getLast?) (head xs) (word post.guards.after_.head?)
  ports : ∀j : Reg,j.val<143 → v.reg j=before.reg j
  leftPort : v.reg 147=wingEnd old.idx.loc wings.left
  rightPort : v.reg 148=wingEnd old.idx.loc wings.right
  frame : ∀i∈before.heap.keys,∀f,(f=1 → i∉(wings.right.map old.idx.loc).head?) →
    (f=6 → i∉(wings.left.map old.idx.loc).head?) → read v.heap i f=read before.heap i f
  joined : JoinedChain v before.heap.keys wings.left mid wings.right old.idx.loc

theorem merge_lists (l m r : List Point) :
    l.tail.reverse++(l.head?.toList++m++r.head?.toList)++r.tail=l.reverse++m++r := by
  cases l <;> cases r <;> simp [List.reverse_cons,List.append_assoc]

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
