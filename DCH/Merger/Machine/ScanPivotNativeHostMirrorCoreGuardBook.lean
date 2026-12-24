module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardFrame
import Mathlib.Tactic

/-! The old certificate archive attaches each outward thread to its source shells. Its two equality words use spare slots on the owner book. Reading them costs three pointer instructions. -/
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

def lostField (g : Bool) : Fin 9 := if g then 5 else 4

structure Directory (deck : Deck manager φ h d) where
  addr : ReversePatch.Links.Ref→ℕ
  rows : Bool→List (GuardSeek.Row (I.side (!d)).toFinset (I.side d).toFinset deck.model.G)
  record : ∀g,GuardFingers.Side h g deck.model.arc.main.certs deck.model.arc.main.equalities (rows g)
    (deck.node addr) (relocated φ manager.source d)
  away : ∀g z,z∈rows g → z.addr∉footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
    (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ manager.source)
  separate : ∀g z,z∈rows g → ∀q∈UpperChain (discretize (I.side d).toFinset deck.model.G),
    z.addr≠deck.store.idx.loc q
  locations : ∀g z,z∈(record g).incidences → z.1∉footprint (φ manager.source.root) (φ manager.source.l)
    (φ manager.source.r) (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ manager.source)
  edges : ∀v (m : v∈deck.proof.slab.marks) g,
    read h (deck.store.idx.mark v m).book (lostField g)=some (BridgeCode.name (deck.incident addr v.p g))

theorem Directory.book (index : Directory deck) (land : Landing deck p L after) :
    ∃r b,after.reg 49=.ptr r ∧ read after.heap r 8=some (.ptr b) ∧
      ∀g,read after.heap b (lostField g)=some (BridgeCode.name (deck.incident index.addr p g)) := by
  let res := land.result
  let idx := deck.store.idx
  let v := res.cursor.center
  have m : v∈deck.proof.slab.marks := (congrArg (v ∈ ·) res.original).mp (by simp [v,ApplyShortcuts.Cursor.chain])
  have same : v.p=p := (congrArg SpliceView.old res.view).trans land.post.old
  obtain ⟨r,at_,ptr⟩ := land.post.oldRoom
  have mem := idx.roots v m
  have root : r=idx.room v.p := Word.ptr.inj (Option.some.inj (at_.symm.trans (by rw [←same];exact mem)))
  let row := idx.mark v m
  have away := idx.privateMarks _ m
  refine ⟨idx.room v.p,row.book,(res.low_reg _ (by decide) (by decide)).trans (ptr.trans (congrArg Word.ptr root)),?_,?_⟩
  · exact res.private_read (away _ (by simp [ClippedLookup.Mark.rows])) (by decide)
      (fun bad => False.elim ((show ¬((8:Fin 9)=1 ∨ (8:Fin 9)=6) by decide) bad)) row.reference
  intro g
  have initial := index.edges v m g
  have value := initial.trans (congrArg (fun z => some (BridgeCode.name (deck.incident index.addr z g))) same)
  exact res.private_read (away _ (by simp [row,ClippedLookup.Mark.rows])) (by cases g <;> decide)
    (fun bad => by cases g <;> rcases bad with bad|bad <;> contradiction) value

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
