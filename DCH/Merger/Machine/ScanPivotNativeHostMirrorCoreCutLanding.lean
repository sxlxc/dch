module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutDeck
import Mathlib.Tactic

/-! The saved bridge scene, exact label pass and linked changed middle agree with the selected certificate model on either input. -/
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

variable {manager : Direct.Active I} {deck : Deck manager φ h d}

structure Landing (deck : Deck manager φ h d) (p : Point) (L : List Point) (after : Mem) where
  splice : Mem
  xs : List Cell
  stage_ : Mem
  packet : PacketView (Mirror.inside h (φ manager.source.root)) stage_ I (φ manager.source.root)
    (φ manager.source.l) (φ manager.source.r) (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ))
    (book φ manager.source) p L xs (xs.map (fun x => (x.point,x.base)))
  bases : ∀x∈xs,x.base∉h.keys
  post : SplicePost h splice I d p L (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
    (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ manager.source) xs
    (incidences φ manager.source.slots)
  result : CutPost deck.store post after
  left : Point
  right : Point
  bounds : SplicePost.Region post deck.model.arc.low deck.model.arc.high left right
  finger : Reestablish.Cursor (UpperChain (discretize initial_ deck.model.G)) post.view.old.1
  found : FoundClip (G:=deck.model.G) post (localMark φ deck.proof.slab.markAt) deck.proof.slab.get finger
  clip : ClipEntry result.staged result.prepared.marked deck.model.G deck.proof.slab.marks
    (deck.proof.slab.labels.map (localNames φ)) finger
  same : clip.clip.at_=result.cursor
  extents : ExtentsReady deck.proof.slab.ranges deck.proof.slab.get clip
  middle : (applyLabels result.cursor L finger.before finger.after left.1 right.1).ret.2=result.mid
  visits : (applyLabels result.cursor L finger.before finger.after left.1 right.1).time≤111*L.length+296

theorem Deck.land (deck : Deck manager φ h d) (valid : manager.Valid)
    (legal : LegalReplace I d p L) (gone : p∉L) (inside : Startup.Inside I d p L)
    {t : Mem}
    {post : SplicePost h t I d p L (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
      (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ manager.source) xs
      (incidences φ manager.source.slots)}
    {stage_ : Mem} (packet : PacketView (Mirror.inside h (φ manager.source.root)) stage_ I (φ manager.source.root)
    (φ manager.source.l) (φ manager.source.r) (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ))
    (book φ manager.source) p L xs (xs.map (fun x => (x.point,x.base))))
    (bases : ∀x∈xs,x.base∉h.keys) (result : CutPost deck.store post after) :
    Nonempty (Landing deck p L after) := by
  have chosen := (deck.chosen.correct valid).1
  obtain ⟨lo,hi,step,bracket⟩ := chosen.in_range inside gone
  have hit : InteriorEdit I d p lo hi deck.model.G deck.model.arc.low deck.model.arc.high := ⟨step,bracket⟩
  have bounds := hit.region deck.store.portal.ready.legal post chosen.ready.domain
  obtain ⟨table,labels⟩ := deck.inputs valid
  obtain ⟨finger,found,_⟩ := result.finger _ table
  obtain ⟨clip,same,extent,built,bill⟩ := result.label legal bounds.left bounds.right labels finger
  rw [deck.gets] at found
  rw [deck.ranges,deck.gets] at extent
  exact ⟨⟨t,xs,stage_,packet,bases,post,result,lo,hi,bounds,finger,found,clip,same,extent,built,bill⟩⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
