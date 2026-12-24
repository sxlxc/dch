module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardPhases
import Mathlib.Tactic

/-! Complete two-phase patch witness for the exact working interval chosen by the PM. A single candidate edit serves both the reverse table and second-phase columns. -/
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

open EqualityIndex

structure Certified (used : Selected index land searched) where
  tab : CandidateTable ((I.replace d p L).side d).toFinset
  back : ColumnArray (UpperChain ((I.replace d p L).side d).toFinset)
  changed : CandidateWindow.Edit deck.model.other land.post.view land.left land.right tab (22*L.length+56)
  columns : CandidateWindow.Columns land.post.valid land.left land.right back
  array : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset deck.model.G))
  entries : CursorResult used.box array used.i.point.1 used.j.point.1
  fringe : FringeInput used.part deck.model.arc.rev land.post.view land.left land.right ((I.replace d p L).side d).toFinset
  first : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset deck.model.G
  last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset deck.model.G
  forward : Sites deck.model.table first last
  reverse : Opposite (K:=deck.model.K) tab forward.bands
  writes : ℕ
  effort : ℕ
  patch : ArchivePatch used.part forward writes
  stream : PhaseStream patch array effort
  tape : EqualityIndex.Pivot.Tape used.part.live stream.initial array stream.raw stream.expenses patch.window.live.slots
  second : stream.Second land.post.view deck.model.arc.rev (land.post.valid.packetArray back) reverse
  reached : patch.old.Reached land.left land.right
  gap : patch.old.low.point.1<land.left.1 ∧ land.right.1<patch.old.high.point.1
  paid : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch deck.model.arc.rev reverse
    (entryWork used.box L.length) effort 125

theorem Selected.certified (used : Selected index land searched)
    (valid : manager.Valid) (legal : LegalReplace I d p L) (ex : exclusive I)
    (gp : GeneralPosition (target_).points) (now : exclusive target_) :
    Nonempty (Certified used) := by
  obtain ⟨tab,back,changed,columns,_⟩ :=
    CandidateWindow.run deck.model.other land.post.valid land.bounds.left land.bounds.right
  rw [land.post.fresh] at changed
  obtain ⟨array,limit,entries,⟨fringe⟩,run,paid⟩ := used.taped valid legal gp now back tab 125 le_rfl
  obtain ⟨first,last,forward,reverse,n,effort,patch,⟨stream,tape,second⟩,reached,gap,bill⟩ :=
    land.post.pivot_budget ex legal run paid
  exact ⟨⟨tab,back,changed,columns,array,entries,fringe,first,last,forward,reverse,n,effort,patch,
    stream,tape,second,reached,gap,bill⟩⟩

def Deck.potential (deck : Deck manager φ h d) :=
  214*archivePotential (I.side (!d)).toFinset (I.side d).toFinset deck.model.arc.main.selected
    (deck.model.arc.rev.selections.image PointCertificate.origin) deck.model.arc.main.energy deck.model.arc.rev.energy 125

def Certified.potential (v : Certified chosen) :=
  214*archivePotential fixed_ nextSide_ v.forward.selected (v.reverse.selections.image PointCertificate.origin)
    v.forward.energy v.reverse.energy 125

def Certified.bill (v : Certified chosen) :=
  22*L.length+56+entryWork chosen.box L.length+v.effort+
    207*v.patch.old.localPart.live.records.length+213*v.patch.window.live.records.length

theorem Certified.bound (v : Certified chosen) :
    249+v.bill+v.potential ≤ deck.potential+2500000*(1+L.length) := by
  have cost := v.paid.charge
  unfold phaseFee at cost
  unfold bill potential Deck.potential
  omega

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
