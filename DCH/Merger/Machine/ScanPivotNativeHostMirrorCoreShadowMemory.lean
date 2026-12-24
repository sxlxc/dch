module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowFields
import Mathlib.Tactic

/-! The physical source threads under the phase pass contain the exact candidate table for each direction, even on the freshly wired side. The address returned by a successful test is the ordinary locator for that source point. -/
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

local notation "newA_" => land.post.chain false
local notation "newB_" => land.post.chain true
local notation "landed_" => (activeRows (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
  (land.post.chain false) (land.post.chain true) land.post.loc)
local notation "marked_" => land.result.prepared.marked

theorem Tested.threads (st : Tested cert target) (g : Bool) :
    SourceSplice.Thread target.heap (headers (φ manager.source.l) (φ manager.source.r) g) (land.post.chain g) ∧
      ∀c∈land.post.chain g,read target.heap c.addr 2=some (.ptr (land.post.loc c.point)) := by
  have entry := land.result.prepared.entry
  have source := entry.scene.sources g
  have hdr : headers (φ manager.source.l) (φ manager.source.r) g∈landed_ := by
    apply active_cases.mpr
    left
    cases g <;> simp [headers]
  have member (c) (m : c∈land.post.chain g) : c∈newA_++newB_ := by
    cases g
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ m
  have rows (i) (m : i∈(land.post.chain g).map Cell.addr) : i∈landed_ := by
    obtain ⟨q,hit,rfl⟩ := List.mem_map.mp m
    exact active_cases.mpr (.inr (.inl (List.mem_map_of_mem (member _ hit))))
  have forward := source.forward.2.copy (fun _ m => st.marked_frame (rows _ m) _)
  refine ⟨⟨⟨(st.marked_frame hdr 1).trans source.forward.1,forward⟩,
    ⟨(st.marked_frame hdr 8).trans source.backward.1,
      source.backward.2.copy (fun _ m => st.marked_frame (rows _ (List.mem_reverse.mp m)) _)⟩,
    source.unique,build_chain _ forward ?_⟩,?_⟩
  · intro c m
    have payload := Chain.hasPayload source.cells m
    exact ⟨(st.marked_frame (rows _ (List.mem_map_of_mem m)) _).trans payload.1,base_copy payload.2
      (fun j _ => st.marked_frame (active_cases.mpr (.inr (.inr (.inl (List.mem_map_of_mem (member _ m)))))) j)⟩
  intro c m
  exact (st.marked_frame (rows _ (List.mem_map_of_mem m)) _).trans (entry.scene.back g c m)

theorem Tested.memory (st : Tested cert target) (g : Bool)
    (tab : CandidateTable ((I.replace d p L).side g).toFinset) :
    Direct.Junction.Memory target.heap land.post.loc tab ((land.post.chain g).map Cell.addr) := by
  obtain ⟨path,names⟩ := st.threads g
  have points : (land.post.chain g).map Cell.point=UpperChain ((I.replace d p L).side g).toFinset :=
    land.result.prepared.entry.scene.points g
  refine ⟨⟨(List.nodup_cons.mp path.unique).2,⟨_,path.forward.2⟩,⟨_,path.backward.2⟩⟩,?_,?_⟩
  · have got := Direct.Junction.read_rows (pre:=[]) (src:=land.post.chain g) path
    rw [points] at got
    rw [←List.map_map,CandidateWindow.canonical]
    exact got
  change _=tab.data.toList.map ((fun p => some (Word.ptr (land.post.loc p))) ∘ SiteInput.p)
  rw [List.map_map,←List.map_map (g:=fun p => some (Word.ptr (land.post.loc p))),tab.points,←points,List.map_map]
  exact List.map_congr_left names

theorem Tested.stationary (st : Tested cert target) :
    Direct.Junction.Memory target.heap land.post.loc deck.model.table ((land.post.chain (!d)).map Cell.addr) := by
  have mem := st.memory (!d)
  rw [fixedSide] at mem
  exact mem deck.model.table

theorem Tested.moving (st : Tested cert target) :
    Direct.Junction.Memory target.heap land.post.loc cert.tab ((land.post.chain d).map Cell.addr) :=
  st.memory d cert.tab

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
