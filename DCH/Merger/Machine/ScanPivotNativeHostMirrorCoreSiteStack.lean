module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteBook
import Mathlib.Tactic

/-! Each station cut computed by the certificate has a real descriptor, including coincident columns. All descriptors are new cells in a single stack. -/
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

def holdFirst : BridgeCode.Code := .seq (assign (.copy 146 140)) (assign (.copy 147 141))
def siteSaved : Routine 192 9 := .seq 5 (holdFirst.code 5) Bands.siteRun

def siteCharge (cert : Certified chosen) := Bands.feeAt cert.array chosen.stations+12

theorem Certified.old_count (v : Certified chosen) :
    chosen.stations.length≤v.patch.old.localPart.live.records.length := by
  simp only [Selected.stations,List.length_map,Expanded.localPart,Sites.append_records,List.length_append]
  omega

theorem Certified.sites_cost (v : Certified chosen) : siteCharge v≤4*v.bill := by
  obtain ⟨_,sz,_⟩ := v.entries
  have len := chosen.box.middle_le.1
  have count := v.old_count
  unfold siteCharge Bands.feeAt Certified.bill entryWork Buffer.materialize
  omega

structure Stacked (v : Certified chosen) (target : Mem) where
  source : Mem
  scene : Projected v source
  size : target.size=source.size+chosen.stations.length
  grows : Grows source.heap target.heap
  frames : Bands.Frames target.heap scene.rows.addr source.heap.keys (source.reg 146) (source.reg 147) .nil
    chosen.stations (v.array.splitSites chosen.part.live.cuts).cuts (target.reg 149)
  finish : target.reg 148=.ptr (deck.node index.addr chosen.j)
  low : target.reg 140=source.reg 146
  succ : target.reg 141=source.reg 147
  regs : ∀i : Reg,i.val<146 → i∉[140,141,142] → target.reg i=source.reg i

theorem Stacked.first_output (z : Stacked cert target) :
    Nonempty (Bands.Output target (cert.array.vertical chosen.i.point.1) 143 144 145) :=
  ⟨⟨z.scene.left.values,z.scene.left.correct,(z.regs 143 (by decide) (by decide)).trans z.scene.left.x,
    (z.regs 144 (by decide) (by decide)).trans z.scene.left.y,(z.regs 145 (by decide) (by decide)).trans z.scene.left.scale⟩⟩

theorem Projected.stack (z : Projected cert projected) (legal : LegalReplace I d p L) (v : Stations index) :
    ∃t,siteSaved.Runs projected t (siteCharge cert) (projected.size+26) ∧ Nonempty (Stacked cert t) := by
  obtain ⟨_,_,valid,_⟩ := cert.entries
  have pin : ∀i : Reg,i.val<143 → projected.reg i=searched.reg i :=
    fun i m => (z.regs i m).trans (z.rows.held i (by omega))
  have first := (pin 60 (by decide)).trans chosen.first
  have last := (pin 61 (by decide)).trans chosen.last
  have null := (pin 5 (by decide)).trans ((chosen.ports 5 (by decide)).trans
    ((land.result.ports _ (by decide)).trans land.result.input.null))
  have zero := (pin 19 (by decide)).trans ((chosen.ports 19 (by decide)).trans
    ((land.result.ports _ (by decide)).trans land.result.input.zero))
  have le := chosen.interval.1.trans chosen.interval.2
  have prior := z.rows.found.initial (c:=land.clip.clip.cursor) cert.array z.edges (upperChain_increasing _)
    chosen.interval (chosen.inner _ ⟨le_rfl,le⟩) (valid _ ⟨le_rfl,le⟩)
  rw [←z.low,←z.succ] at prior
  have sorted : (Bands.columns chosen.stations).Pairwise (·≤·) := chosen.columns ▸ cuts_sorted chosen.part.live
  have bounds : ∀x∈Bands.columns chosen.stations,cert.array.Valid x ∧ InnerSpan (UpperChain roof_) x := by
    rw [chosen.columns,chosen.part.live.cuts_keys]
    intro x hit
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hit
    have p' := chosen.part.live.record_range p m
    exact ⟨valid _ ⟨p'.1.le,p'.2⟩,chosen.inner _ ⟨p'.1.le,p'.2⟩⟩
  have same := z.heap.trans z.rows.heap
  let saved_ := (projected.put 140 (projected.reg 146)).put 141 (projected.reg 147)
  have init : holdFirst.exec projected=some saved_ := rfl
  obtain ⟨u,run,sz,g,frames,done_,keep⟩ := Bands.site_run saved_ cert.array (upperChain_increasing _)
    (z.heap ▸ z.rows.found.thread) prior first last (same ▸ cert.line legal v) sorted bounds null zero
  have len := cert.old_count.trans cert.stream.oldSize
  rw [chosen.columns] at frames
  have both := Routine.seq_runs 5 (holdFirst.sound 5 init).1 run
  have cost : holdFirst.cost≤3 := by decide
  have sh : saved_.size=projected.size := rfl
  refine ⟨u,both.mono (by unfold siteCharge;omega) (by omega),
    ⟨⟨projected,z,sz,g,frames,done_,keep 140 (by decide) (by decide),keep 141 (by decide) (by decide),?_⟩⟩⟩
  intro i low m
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  exact (keep i low m.2.2).trans (by simp [saved_,Store.put,m.1,m.2.1])

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
