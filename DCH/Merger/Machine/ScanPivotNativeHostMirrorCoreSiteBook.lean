module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteRun
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowReady
public import DCH.Merger.SearchSpineAdjacent
import Mathlib.Tactic

/-! The forward station link is the link in the old spine. Only links of records in the exposed interval are read. -/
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
structure Stations (idx : Directory deck) : Prop extends StoredGuards idx where
  next : ∀z∈GuardIndex.ends deck.model.arc.main.certs deck.model.arc.main.equalities,
    read h (deck.node idx.addr z) 2=some (.ptr (idx.addr
      (deck.model.links.next (Spine.address deck.model.arc.high.point z))))

theorem Selected.station_link (chosen : Selected index land searched) (v : Stations index) {z : prior_}
    (stored : z∈endNames_) :
    read searched.heap (addr_ z) 2=some (.ptr (index.addr
      (deck.model.links.next (Spine.address deck.model.arc.high.point z)))) := by
  rw [chosen.heap]
  exact land.result.private_read (v.private_ z stored) (by decide)
    (fun bad => by rcases bad with b|b <;> contradiction) (v.next z stored)

private theorem column_eq {i : ℕ} {p q : Point} (a : Column h i p) (b : Column h i q) : p.1=q.1 := by
  obtain ⟨x,pos,num,den⟩ := a
  obtain ⟨y,_,u,v⟩ := b
  have same := Word.scalar.inj (Option.some.inj (den.symm.trans v))
  subst y
  exact mul_right_cancel₀ pos.ne' (Word.scalar.inj (Option.some.inj (num.symm.trans u)))

theorem site_line {S T : Finset Point} {table : CandidateTable S} {i j : SiteEnd S T H}
    (ss : Sites table i j) (g : Links.Store) (high : Point) (map : Links.Ref→ℕ)
    (chain : (i::ss.records).IsChain (Spine.Adjacent g high))
    (valid : ∀z∈i::ss.records,Column h (map (Spine.address high z)) z.point ∧
      read h (map (Spine.address high z)) 2=some (.ptr (map (g.next (Spine.address high z))))) :
    Bands.Line h (map (Spine.address high i)) (map (Spine.address high j))
      (ss.records.map fun z => (map (Spine.address high z),z.point)) := by
  induction ss with
  | done i => exact .done _
  | @step i j k cell tail ih =>
    have pair := List.isChain_cons_cons.mp chain
    have next := (valid i List.mem_cons_self).2
    rw [pair.1.1] at next
    have later := fun z (m : z∈j::tail.records) => valid z (List.mem_cons_of_mem i m)
    apply Bands.Line.step _ next (later j List.mem_cons_self).1 (ih pair.2 later)
    intro same
    have eq := (valid i List.mem_cons_self).1
    rw [same] at eq
    exact (cell.width.trans_le tail.order).ne (column_eq eq (later k tail.last_record).1)

theorem cuts_sorted {S T : Finset Point} {table : CandidateTable S} {i j : SiteEnd S T H}
    (ss : Sites table i j) : ss.cuts.Pairwise (·≤·) := by
  induction ss with
  | done => exact .nil
  | step _ tail ih => exact List.pairwise_cons.mpr ⟨fun _ m => (tail.order_cuts _ m).le,ih⟩

def Selected.stations (chosen : Selected index land searched) :=
  chosen.part.live.records.map fun z => (deck.node index.addr z,z.point)

theorem Selected.columns (chosen : Selected index land searched) :
    Bands.columns chosen.stations=chosen.part.live.cuts := by
  simp [Bands.columns,Selected.stations,Sites.cuts_keys,Function.comp_def]

theorem Certified.line (cert : Certified chosen) (legal : LegalReplace I d p L) (v : Stations index) :
    Bands.Line searched.heap (addr_ chosen.i) (addr_ chosen.j) chosen.stations := by
  have chain := Spine.Resident.adjacent deck.valid.rep.live cert.fringe (land.post.pivot_visible legal)
  apply site_line chosen.part.live deck.model.links deck.model.arc.high.point index.addr chain
  intro z m
  have stored : z∈endNames_ := by
    rcases List.mem_cons.mp m with rfl|mem
    · exact chosen.left.record
    exact chosen.part.indexed z mem
  exact ⟨chosen.guard_column v.toStoredGuards stored,chosen.station_link v stored⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
