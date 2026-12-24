module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCutEntry
public import DCH.Merger.Machine.ReplaceSplicePhases
import Mathlib.Tactic

/-! The two lost-equality words are the images of resident spine references, independent of the marker scan. Derive each slot from the model's stored equality cache. -/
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

def Deck.node (deck : Deck manager φ h d) (addr : ReversePatch.Links.Ref→ℕ) :
    SiteEnd (I.side (!d)).toFinset (I.side d).toFinset deck.model.G → ℕ :=
  addr ∘ Spine.address deck.model.arc.high.point

def Deck.incident (deck : Deck manager φ h d) (addr : ReversePatch.Links.Ref→ℕ) (p : Point) (g : Bool) :=
  (deck.model.cache.regs.moving (p,g)).map addr

theorem Deck.register (deck : Deck manager φ h d) (addr : ReversePatch.Links.Ref→ℕ)
    {q : Word} {x : Option ReversePatch.Links.Ref}
    (reg : Spine.Register deck.model.arc.main (deck.node addr) q x) : BridgeCode.name (x.map addr)=q := by
  cases reg with
  | empty => rfl
  | full host =>
    obtain ⟨_,_,rfl,rfl⟩ := host
    rfl

theorem Landing.guard_slots (land : Landing deck p L after) (valid : manager.Valid)
    (legal : LegalReplace I d p L) (addr : ReversePatch.Links.Ref→ℕ) :
    ∀g z,Capture.chosen land.post.view g=some z →
      WorkingGuard.Slot g whole_ (deck.node addr) z.1 (BridgeCode.name (deck.incident addr p g)) := by
  let ss := deck.model.arc.main
  let br := land.bounds
  have ok := (deck.chosen.correct valid).1
  have edit := land.post.valid
  have cuts := deck.store.rep.localCut
  have shown := land.post.pivot_visible legal
  have lo := edit.old_left_link br.left
  have hi := edit.old_right_link br.right
  have le := (owner_before false deck.model.arc.low).trans br.bracket.1
  have ge := br.bracket.2.trans (neg_le_neg_iff.mp (owner_before true deck.model.arc.high))
  have ld := Set.mem_Icc.mpr ⟨le,(lo.2.2.1.trans hi.2.2.1).le.trans ge⟩
  have rd := Set.mem_Icc.mpr ⟨le.trans (lo.2.2.1.trans hi.2.2.1).le,ge⟩
  have span := span_between (endpoint_inner deck.model.arc.low) (endpoint_inner deck.model.arc.high)
    ⟨le.trans lo.2.2.1.le,hi.2.2.1.le.trans ge⟩
  have diff : land.post.view.old∉fixed_ :=
    fun m => Finset.disjoint_left.mp ok.ready.geometry.dis m (upperVertices_subset _ hi.1)
  obtain ⟨inner,above⟩ := exposed_above edit br.left br.right shown diff span cuts
  obtain ⟨i,j,li,rj,_⟩ := ss.from_exposed edit br.left br.right shown diff cuts ld rd
    ⟨_,List.mem_cons_self,br.bracket.1⟩ ⟨_,ss.last_record,br.bracket.2⟩
  have indexed := ok.indexed.stored
  have faces := ok.indexed.paired.faces_ ok.ready
  obtain ⟨a,one⟩ := witness_slot false land.left.1 ss (deck.node addr)
  obtain ⟨b,two⟩ := witness_slot true land.right.1 ss (deck.node addr)
  have first := indexed.lookup (right:=false) ok.live ok.ready.geometry faces lo ld inner above li one
  have last := indexed.lookup (right:=true) ok.live ok.ready.geometry faces hi rd inner above rj two
  rw [land.post.old] at first last
  intro g z e
  cases g
  · have eq : land.left=z := Option.some.inj (br.left.symm.trans e)
    rw [←eq,Deck.incident,deck.register addr first]
    exact one
  have eq : land.right=z := Option.some.inj (br.right.symm.trans e)
  rw [←eq,Deck.incident,deck.register addr last]
  exact two

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
