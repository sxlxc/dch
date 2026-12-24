module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteEntry
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReuseRun
import Mathlib.Tactic

/-! Lift initial classifications from the resident stationary homogeneous records through splice, clipping and the guard spine to the exact forward site descriptors. -/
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

variable {cert : Certified chosen} {projected target : Mem}

structure Heights (idx : Directory deck) : Prop extends Stations idx where
  stored : ∀z∈GuardIndex.ends deck.model.arc.main.certs deck.model.arc.main.equalities,
    Sample h (deck.node idx.addr z) z.point

theorem Selected.guard_sample (chosen : Selected index land searched) (v : Heights index) {z : prior_}
    (stored : z∈endNames_) : Sample searched.heap (addr_ z) z.point := by
  rw [chosen.heap]
  obtain ⟨a,at_,num,y,den⟩ := v.stored z stored
  exact ⟨a,at_,land.result.private_read (v.private_ z stored) (by decide)
    (fun bad => by rcases bad with b|b <;> contradiction) num,
    land.result.private_read (v.private_ z stored) (by decide) (fun bad => by rcases bad with b|b <;> contradiction) y,
    land.result.private_read (v.private_ z stored) (by decide) (fun bad => by rcases bad with b|b <;> contradiction) den⟩

theorem Stacked.guard_sample (st : Stacked cert target) (v : Heights index) {z : prior_}
    (stored : z∈endNames_) : Sample target.heap (addr_ z) z.point :=
  st.grows.sample ((st.scene.heap.trans st.scene.rows.heap) ▸ chosen.guard_sample v stored)

structure Tested (v : Certified chosen) (target : Mem) where
  stacked : Mem
  prior : Stacked v stacked
  protected_ : Bands.Preserved stacked.heap target.heap prior.source.heap.keys
  first : target.reg 156=Bands.status chosen.i.point (v.array.vertical chosen.i.point.1)
  rows : Bands.Directed target.heap prior.scene.rows.addr prior.source.heap.keys (target.reg 140) (target.reg 141) .nil
    chosen.stations (v.array.splitSites chosen.part.live.cuts).cuts (target.reg 150)
  ports : ∀i : Reg,i.val<149 → target.reg i=stacked.reg i

theorem Stacked.tested (st : Stacked cert target) (v : Heights index) :
    ∃t,Bands.classify.Runs target t (32*chosen.stations.length+32) target.size ∧ Nonempty (Tested cert t) := by
  obtain ⟨projection⟩ := st.first_output
  have pin : ∀i : Reg,i.val<140 → target.reg i=searched.reg i := by
    intro i low
    have diff (l : Reg) (hi : 140≤l.val) : i≠l := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
    exact (st.regs i (by omega) (by simp [diff 140 (by decide),diff 141 (by decide),diff 142 (by decide)])).trans
      ((st.scene.regs i (by omega)).trans (st.scene.rows.held i (by omega)))
  have first := (pin 60 (by decide)).trans chosen.first
  have null := (pin 5 (by decide)).trans ((chosen.ports 5 (by decide)).trans
    ((land.result.ports _ (by decide)).trans land.result.input.null))
  have zero := (pin 19 (by decide)).trans ((chosen.ports 19 (by decide)).trans
    ((land.result.ports _ (by decide)).trans land.result.input.zero))
  have heights : ∀z∈chosen.stations,Sample target.heap z.1 z.2 := by
    intro z m
    obtain ⟨a,hit,rfl⟩ := List.mem_map.mp m
    exact st.guard_sample v (chosen.part.indexed a hit)
  obtain ⟨t,run,held,rows,tag,kept⟩ := Bands.classify_run target st.frames first
    (st.guard_sample v chosen.left.record) projection null zero heights
  refine ⟨t,run,⟨⟨target,st,held,tag,?_,kept⟩⟩⟩
  rw [kept 140 (by decide),kept 141 (by decide),st.low,st.succ]
  exact rows

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
