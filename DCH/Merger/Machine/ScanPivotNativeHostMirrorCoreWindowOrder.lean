module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowEntry
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowProject
import Mathlib.Tactic

/-! Load the actual endpoints delimiting the clipped split array supplied to the two-phase proof. Its first and past positions are justified by the neighboring samples loaded by the PM. -/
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

variable {target : Mem} {cert : Certified chosen}

theorem Selected.inner (used : Selected index land searched) :
    ∀x∈Set.Icc used.i.point.1 used.j.point.1,InnerSpan (UpperChain roof_) x := by
  intro x m
  exact (discretize_innerSpan _).mpr (land.bounds.domain x
    ⟨used.part.before.order.trans m.1,m.2.trans used.part.after.order⟩).2

theorem Rows.incident (rows : Rows chosen target) (cert : Certified chosen) :
    Nonempty (Bands.Edges target cert.array chosen.i.point.1 chosen.j.point.1) := by
  obtain ⟨_,sz,valid,_⟩ := cert.entries
  have le := chosen.interval.1.trans chosen.interval.2
  exact rows.found.edges (c:=land.clip.clip.cursor) cert.array (upperChain_increasing _) chosen.interval
    (chosen.inner _ ⟨le_rfl,le⟩) (chosen.inner _ ⟨le,le_rfl⟩) valid sz

structure Projected (v : Certified chosen) (target : Mem) where
  loaded : Mem
  rows : Rows chosen loaded
  edges : Bands.Edges loaded v.array chosen.i.point.1 chosen.j.point.1
  heap : target.heap=loaded.heap
  left : Bands.Output target (v.array.vertical chosen.i.point.1) 143 144 145
  right : Bands.Output target (v.array.vertical chosen.j.point.1) 159 160 161
  low : target.reg 146=.ptr edges.i
  succ : target.reg 147=.ptr edges.j
  pred : target.reg 148=.ptr edges.u
  high : target.reg 149=.ptr edges.v
  regs : ∀i : Reg,i.val<143 → target.reg i=loaded.reg i

theorem Rows.project (rows : Rows chosen target) (cert : Certified chosen) (v : StoredGuards index) :
    ∃t,(Bands.align.code 5).Runs target t 250 target.size ∧ Nonempty (Projected cert t) := by
  obtain ⟨edges⟩ := rows.incident cert
  have first := (rows.held 60 (by decide)).trans chosen.first
  have last := (rows.held 61 (by decide)).trans chosen.last
  have low := chosen.guard_column v chosen.left.record
  have high := chosen.guard_column v chosen.right.record
  obtain ⟨t,run,heap,⟨a⟩,⟨b⟩,i,j,u,w,regs⟩ := Bands.align_runs target
    (lo:=chosen.i.point) (hi:=chosen.j.point) edges first last (rows.heap ▸ low) (rows.heap ▸ high)
  exact ⟨t,run,⟨⟨target,rows,edges,heap,a,b,i,j,u,w,regs⟩⟩⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
