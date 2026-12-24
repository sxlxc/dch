module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardBook
import Mathlib.Tactic

/-! Lift both marked guard threads and shell fingers through the clipped splice. The physical searches retain their original incidence addresses. -/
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

private theorem copy_rows (land : Landing deck p L after) (index : Directory deck) (g : Bool)
    (zs : List (GuardSeek.Row fixed_ initial_ G_)) (subset : zs⊆index.rows g)
    (thread : GuardSeek.Thread h g (deck.node index.addr) zs) :
    GuardSeek.Thread after.heap g (deck.node index.addr) zs := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    have in_ := subset (List.mem_cons_self (a:=z))
    have carry := index.away g z in_
    have sep := index.separate g z in_
    exact ⟨land.result.private_read carry (by cases g <;> decide) (fun _ => sep) thread.1,
      land.result.private_read carry (by cases g <;> decide) (fun _ => sep) thread.2.1,
      ih (fun _ m => subset (.tail _ m)) thread.2.2⟩

theorem Directory.retained (index : Directory deck) (land : Landing deck p L after) (g : Bool) :
    Nonempty (GuardFingers.Side after.heap g (whole_).certs (whole_).equalities (index.rows g)
      (deck.node index.addr) (land.post.guards.before++land.post.guards.after_)) := by
  let side := index.record g
  refine ⟨⟨side.archive,copy_rows land index g _ (List.Subset.refl _) side.thread,side.incidences,?_,?_⟩⟩
  · intro z zm
    exact land.result.private_read (index.locations g z zm) (by decide)
      (fun bad => False.elim ((show ¬((2:Fin 9)=1 ∨ (2:Fin 9)=6) by decide) bad)) (side.fingers z zm)
  intro x xm
  have member : x∈relocated φ manager.source d := by
    unfold relocated
    rw [land.post.guards.source]
    rcases List.mem_append.mp xm with first|last
    · exact List.mem_append_left _ first
    exact List.mem_append_right _ (.tail _ last)
  obtain ⟨i,hit,rd⟩ := side.attached x member
  have shell := Retained.side_in member
  have prior := land.post.navigation _ xm (GuardFingers.sourceField g)
    (by cases g <;> simp [GuardFingers.sourceField]) _ rd
  refine ⟨i,hit,land.result.protect (Retained.read_live rd) (by cases g <;> decide) ?_ prior⟩
  intro _ q visible eq
  apply deck.store.idx.privateChain q visible
  rw [←eq]
  unfold footprint
  exact .tail _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem shell)))))

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
