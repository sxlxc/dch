module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardEntry
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowCapture
import Mathlib.Tactic

/-! Physical storage for the two selected guard columns. Owner records and books need separation from rewired clipped endpoints and from the bridge flags cleared by Remove. -/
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

open Historical GuardIndex ReversePatch
variable {land : Landing deck p L after}
local notation "whole_" => (deck.model.arc.main)
local notation "other_" => (deck.model.arc.rev)
local notation "G_" => (deck.model.G)
local notation "K_" => (deck.model.K)
local notation "prior_" => (SiteEnd fixed_ initial_ G_)
local notation "later_" => (SiteEnd fixed_ nextSide_ G_)

open Reestablish WorkingGuard
variable {index : Directory deck} {searched : Mem} {chosen : Selected index land searched}
local notation "roof_" => (discretize nextSide_ G_)

local notation "srcCells_" => ((manager.source.A.map (cell φ))++(manager.source.B.map (cell φ)))
local notation "endNames_" => GuardIndex.ends (deck.model.arc.main.certs) (deck.model.arc.main.equalities)
local notation "addr_" => (deck.node index.addr)
local notation "box_" => (Selected.box chosen)
local notation "wings_" => land.result.wings

def Deck.OffRoom (_deck : Deck manager φ h d) (i : ℕ) :=
  ∀q∈(srcCells_).map Cell.point,∀g,roomsAt φ manager.source q g≠i

structure StoredGuards (idx : Directory deck) : Prop where
  columns : ∀z∈GuardIndex.ends deck.model.arc.main.certs deck.model.arc.main.equalities,
    Column h (deck.node idx.addr z) z.point
  private_ : ∀z∈GuardIndex.ends deck.model.arc.main.certs deck.model.arc.main.equalities,
    deck.node idx.addr z∉footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
      (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ manager.source)
  marks : ∀v (m : v∈deck.proof.slab.marks),
    deck.OffRoom (deck.store.idx.mark v m).record ∧ deck.OffRoom (deck.store.idx.mark v m).book ∧
      ∀q∈UpperChain (discretize (I.side d).toFinset deck.model.G),(deck.store.idx.mark v m).book≠deck.store.idx.loc q

theorem Landing.owner_read (land : Landing deck p L after) {i : ℕ} {w : Word}
    (away : i∉footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
      (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ manager.source))
    (room : deck.OffRoom i) (initial : read h i 0=some w) : read after.heap i 0=some w := by
  let done := land.result
  have before := land.post.privateRows i away 0 _ initial
  have prev : read done.prepared.saved.heap i 0=some w := done.prepared.heap ▸ before
  have valid : read done.prepared.marked.heap i 0=some w :=
    (done.prepared.entry.foreign i (Retained.read_live prev) 0 (by decide) (.inr room)).trans prev
  have held := done.prepared.frame.read (.inr (by decide)) valid
  exact (done.frame i (Retained.read_live held) 0 (by intro g;contradiction) (by intro g;contradiction)).trans held

theorem Selected.guard_column (chosen : Selected index land searched) (v : StoredGuards index) {z : prior_}
    (stored : z∈endNames_) : Column searched.heap (addr_ z) z.point := by
  rw [chosen.heap]
  obtain ⟨a,pos,num,den⟩ := v.columns z stored
  exact ⟨a,pos,land.result.private_read (v.private_ z stored) (by decide)
    (fun bad => by rcases bad with b|b <;> contradiction) num,
    land.result.private_read (v.private_ z stored) (by decide) (fun bad => by rcases bad with b|b <;> contradiction) den⟩

theorem Selected.pivot_input (chosen : Selected index land searched) (v : StoredGuards index) :
    Bands.pivotInput searched d land.post.view.old.1 := by
  let res := land.result
  let idx := deck.store.idx
  let x := res.cursor.center
  have m : x∈deck.proof.slab.marks := (congrArg (x ∈ ·) res.original).mp (by simp [x,ApplyShortcuts.Cursor.chain])
  have center : x.p=land.post.view.old := congrArg SpliceView.old res.view
  have same : x.p=p := center.trans land.post.old
  obtain ⟨r,at_,ptr⟩ := land.post.oldRoom
  have mem := idx.roots x m
  have root : r=idx.room x.p := Word.ptr.inj (Option.some.inj (at_.symm.trans (by rw [←same];exact mem)))
  let row := idx.mark x m
  have away := idx.privateMarks _ m
  have off := v.marks x m
  refine ⟨idx.room x.p,row.book,row.record,(chosen.ports 49 (by decide)).trans
    ((res.low_reg _ (by decide) (by decide)).trans (ptr.trans (congrArg Word.ptr root))),?_,?_,?_⟩
  · rw [chosen.heap]
    exact res.private_read (away _ (by simp [ClippedLookup.Mark.rows])) (by decide)
      (fun bad => by rcases bad with b|b <;> contradiction) row.reference
  · rw [chosen.heap]
    have path := row.entry
    have fresh := away row.book (by simp [row,ClippedLookup.Mark.rows])
    by_cases g : ClippedLookup.sourceField d=0
    · rw [g] at path ⊢
      exact land.owner_read fresh off.2.1 path
    exact res.private_read fresh g (fun _ => off.2.2) path
  rw [chosen.heap,←center]
  exact land.owner_read (away _ (by simp [row,ClippedLookup.Mark.rows])) off.1 row.column

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
