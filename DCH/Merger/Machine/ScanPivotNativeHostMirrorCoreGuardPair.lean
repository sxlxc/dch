module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardSignal
import Mathlib.Tactic

/-! Choose both endpoints of the two-phase certificate directly from the retained source and spine rows. The returned interval is the one used by the repair proof. -/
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

def seek : Routine 192 9 := .seq 5 heads WorkingGuard.choosePair

structure Selected (index : Directory deck) (land : Landing deck p L after) (v : Mem) where
  i : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset deck.model.G
  j : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset deck.model.G
  part : deck.model.arc.main.Local i j
  first : v.reg 60=.ptr (deck.node index.addr i)
  last : v.reg 61=.ptr (deck.node index.addr j)
  left : Choice false deck.model.arc.main.certs deck.model.arc.main.equalities land.left.1 land.post.view.old.1 i
  right : Choice true deck.model.arc.main.certs deck.model.arc.main.equalities land.right.1 land.post.view.old.1 j
  covers : part.live.Covers deck.model.arc.main.selected
  heap : v.heap=after.heap
  ports : ∀r : Reg,r∉[0,4,50,51,56,57,58,59,60,61] → v.reg r=after.reg r

theorem Directory.seek_runs (index : Directory deck) (land : Landing deck p L after)
    (valid : manager.Valid) (legal : LegalReplace I d p L) :
    ∃v,seek.Runs after v 249 after.size ∧ Nonempty (Selected index land v) := by
  obtain ⟨u,run,heap,access,keep,nil_⟩ := index.heads land valid legal
  have ok := (deck.chosen.correct valid).1
  have br := land.bounds
  have diff : land.post.view.old∉fixed_ :=
    fun m => Finset.disjoint_left.mp ok.ready.geometry.dis m
      (upperVertices_subset _ (land.post.valid.old_right_link br.right).1)
  obtain ⟨v,i,j,part,pair,same,low,high,held,first,last,covers⟩ :=
    WorkingGuard.pair_runs whole_ (deck.node index.addr) u land.post.valid br.left br.right
      (land.post.pivot_visible legal) diff deck.store.rep.localCut br.bracket
      (access false _ br.left) (access true _ br.right) nil_ (whole_).apart ok.ready.forward
  have size : u.size=after.size := congrArg (fun h : Storage => h.keys.card) heap
  have joined := Routine.seq_runs 5 run pair
  refine ⟨v,joined.mono le_rfl (by rw [size,max_self]),
    ⟨⟨i,j,part,low,high,first,last,covers,same.trans heap,?_⟩⟩⟩
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  exact (held _ (by simp [free])).trans (keep _ (by simp [free]))

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
