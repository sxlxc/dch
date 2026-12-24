module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutFinger
import Mathlib.Tactic

/-! At the saved certificate boundary, the mathematical label pass reads precisely the clipped middle linked by the costed program. -/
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

variable {splice : Mem} {old : Archive W φ h d H marks}
variable {post : SplicePost h splice I d p L (φ W.root) (φ W.l) (φ W.r)
  (W.A.map (cell φ)) (W.B.map (cell φ)) (book φ W) xs (incidences φ W.slots)}

open EqualityIndex

def CutPost.staged (done : CutPost old post after) :=
  keepPostLow post done.prepared.saved done.prepared.heap done.prepared.low

theorem CutPost.label (done : CutPost old post after) (legal : LegalReplace I d p L)
    (left : post.view.leftEnd=some lo) (right : post.view.rightEnd=some hi)
    {labels : List EdgeNames} (tags : List.Forall₂ (NamesAt (cells d al_ br_)) (UpperChain (discretize initial_ H)) labels)
    (finger : Reestablish.Cursor (UpperChain (discretize initial_ H)) post.view.old.1) :
    ∃clip : ClipEntry done.staged done.prepared.marked H marks labels finger,
      clip.clip.at_=done.cursor ∧ ExtentsReady old.idx.guards old.idx.get clip ∧
      (applyLabels done.cursor L finger.before finger.after lo.1 hi.1).ret.2=done.mid ∧
      (applyLabels done.cursor L finger.before finger.after lo.1 hi.1).time≤111*L.length+296 := by
  obtain ⟨clip⟩ := done.prepared.entry.clip_entry legal left right old.rep tags finger
  have x : clip.clip.at_.view L=post.view :=
    (congrArg clip.clip.at_.view post.fresh.symm).trans clip.clip.same
  have at_ := marked_unique _ _ L (clip.clip.source.trans done.original.symm) (x.trans done.view.symm)
  have lc : clip.renew.left.point=lo := Option.some.inj (clip.renew.column.1.symm.trans left)
  have rc : clip.renew.right.point=hi := Option.some.inj (clip.renew.column.2.symm.trans right)
  have core := clip.clip.center
  have bill := clip.clip.time
  simp only [at_,keepPostLow,post.fresh,lc,rc] at core bill
  refine ⟨clip,at_,clip.extents old.index legal,?_,bill⟩
  rw [core,done.center,lowerColumn,upperColumn,left,right];rfl

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
