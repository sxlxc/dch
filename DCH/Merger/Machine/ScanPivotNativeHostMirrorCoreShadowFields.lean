module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowColors
import Mathlib.Tactic

/-! Both source chains and their surviving public handles have their marked-scene fields unchanged after the complete classified prefix. Fresh packet cells use disjoint freshly allocated storage. -/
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

theorem Landing.fresh_or_old (land : Landing deck p L after) {i : ℕ}
    (mem : i∈activeRows (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
      (land.post.chain false) (land.post.chain true) land.post.loc) (live : i∈h.keys) :
    i∈footprint (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
      (manager.source.A.map (cell φ)) (manager.source.B.map (cell φ)) (book φ manager.source) := by
  have each {c : Cell} (m : c∈land.post.chain false++land.post.chain true) : ∃g,c∈land.post.chain g :=
    (List.mem_append.mp m).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  simp only [footprint,List.mem_cons,List.mem_append]
  rcases active_cases.mp mem with hd|sh|bs|pub
  · simpa only [List.mem_cons,List.not_mem_nil,or_false] using
      (show i=φ manager.source.root ∨ i=φ manager.source.l ∨ i=φ manager.source.r ∨
        (i∈(srcCells_).map Cell.addr ∨ i∈(srcCells_).map Cell.base) ∨ i∈(book φ manager.source).map Item.addr from by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hd;tauto)
  · obtain ⟨c,m,rfl⟩ := List.mem_map.mp sh
    obtain ⟨_,old⟩ := each m
    have orig := (land.post.old_or_packet old).resolve_right fun fresh => land.post.packetFresh c fresh live
    exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem orig)))))
  · obtain ⟨c,m,rfl⟩ := List.mem_map.mp bs
    obtain ⟨_,old⟩ := each m
    have orig := (land.post.old_or_packet old).resolve_right fun fresh => land.bases c fresh live
    exact .inr (.inr (.inr (.inl (.inr (List.mem_map_of_mem orig)))))
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp pub
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,old⟩ := each m
  have orig := (land.post.old_or_packet old).resolve_right fun fresh => (land.post.freshHandles c fresh).1 live
  have coord := List.mem_map_of_mem (f:=Cell.point) orig
  obtain ⟨en,at_,_,eq⟩ := deck.store.portal.ready.item coord
  rw [(land.post.allHandles _ coord).1,←eq]
  exact .inr (.inr (.inr (.inr (List.mem_map_of_mem at_))))

theorem Landing.marked_live (land : Landing deck p L after) {i : ℕ}
    (mem : i∈activeRows (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
      (land.post.chain false) (land.post.chain true) land.post.loc) : i∈land.result.prepared.marked.heap.keys := by
  obtain ⟨m,heap,staged⟩ := land.post.staged
  have live : i∈land.result.prepared.saved.heap.keys := by
    rw [land.result.prepared.heap,heap]
    exact staged_rows_live staged i mem
  obtain ⟨row,hrow⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have first : read land.result.prepared.saved.heap i 0=some (row 0) := by simp [FingerTree.Code.read,hrow]
  exact Retained.read_live ((land.result.prepared.entry.active i mem 0 (by decide)).trans first)

theorem Landing.marked_frame (land : Landing deck p L after) {i : ℕ}
    (mem : i∈activeRows (φ manager.source.root) (φ manager.source.l) (φ manager.source.r)
      (land.post.chain false) (land.post.chain true) land.post.loc) :
    i∈after.heap.keys ∧ ∀f,read after.heap i f=read land.result.prepared.marked.heap i f := by
  obtain ⟨m,heap,staged⟩ := land.post.staged
  have live : i∈land.splice.heap.keys := heap ▸ staged_rows_live staged i mem
  have marked := land.marked_live mem
  have single (q) (mq : q∈UpperChain (discretize initial_ G_)) : deck.store.idx.loc q≠i := by
    intro eq
    have stored := deck.store.samples q mq
    obtain ⟨_,_,num,_⟩ := stored
    exact deck.store.idx.privateChain q mq (eq ▸ land.fresh_or_old mem (eq ▸ Retained.read_live num))
  have keep (f) : read after.heap i f=read land.result.prepared.marked.heap i f := by
    have prior := land.result.prepared.frame.2 i marked f (.inl (land.result.new_rooms live))
    refine (land.result.frame i (land.result.prepared.frame.1 marked) f ?_ ?_).trans prior
    · intro _ hit
      obtain ⟨q,m,eq⟩ := List.mem_map.mp (List.mem_of_mem_head? hit)
      exact single q (land.result.wings_old q (List.mem_append_right _ m)) eq
    intro _ hit
    obtain ⟨q,m,eq⟩ := List.mem_map.mp (List.mem_of_mem_head? hit)
    exact single q (land.result.wings_old q (List.mem_append_left _ m)) eq
  obtain ⟨row,hrow⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp marked))
  have first : read land.result.prepared.marked.heap i 0=some (row 0) := by simp [FingerTree.Code.read,hrow]
  exact ⟨Retained.read_live ((keep 0).trans first),keep⟩

theorem Tested.marked_frame (st : Tested cert target) {i : ℕ} (mem : i∈landed_) :
    ∀f,read target.heap i f=read (marked_).heap i f := by
  obtain ⟨alive,keep⟩ := land.marked_frame mem
  have heap := st.prior.scene.heap.trans (st.prior.scene.rows.heap.trans chosen.heap)
  have live : i∈st.prior.source.heap.keys := heap ▸ alive
  intro f
  rw [st.protected_.read i f (.inl live),st.prior.grows.2 i live f,heap,keep f]

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
