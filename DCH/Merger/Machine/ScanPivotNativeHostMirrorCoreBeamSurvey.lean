module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamCell
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamMoving
import Mathlib.Tactic

/-! From the same dispatched Replace execution to all cell-wise splitter windows. The original stationary labels, query sentinels and stack head now belong to the post-shot machine state. -/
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

local notation "stationary_" => (List.map Cell.addr (land.post.chain (!d)))

theorem Tested.anchored (st : Tested cert target) (v : Sourced index)
    {a : PointCertificate (I.side (!d)).toFinset (I.side d).toFinset deck.model.G}
    (mem : a∈deck.model.arc.main.certs) :
    Bands.Beam.Anchored target.heap (addr_ (.selected a)) stationary_ a := by
  obtain ⟨x,mx,_,link⟩ := v.shells a mem
  have guard : SiteEnd.selected a∈endNames_ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ mem)
  have prot := land.owner_read (v.private_ _ guard) (v.rooms _ mem) link
  have heap := st.prior.scene.heap.trans (st.prior.scene.rows.heap.trans chosen.heap)
  have old : read st.prior.source.heap (addr_ (.selected a)) 0=some (.ptr x.addr) := heap ▸ prot
  have live := Retained.read_live old
  have here := (st.protected_.read _ _ (.inl live)).trans (st.prior.grows.read old)
  obtain ⟨j,r,key⟩ := st.selected v mem
  have same := Word.ptr.inj (Option.some.inj (r.symm.trans here))
  have inChain : x∈land.post.chain (!d) := by
    simpa [SplicePost.chain,patched,relocated] using mx
  exact ⟨x.addr,List.mem_map_of_mem inChain,here,same ▸ key⟩

variable {w₁ : Mem} {st : Tested cert target}
theorem RayTable.links (a : RayTable st w₁) (v : Sourced index)
    (z : prior_) (m : z∈chosen.i::chosen.part.live.records) :
    Bands.Beam.Link w₁.heap stationary_ addr_ z := by
  have member : z∈endNames_ := by
    rcases List.mem_cons.mp m with rfl|mem
    · exact chosen.left.record
    exact chosen.part.indexed z mem
  intro c eq
  subst z
  apply Bands.Beam.Anchored.grows _ a.growth
  apply st.anchored v
  rcases Finset.mem_union.mp member with hit|hit
  · obtain ⟨b,in_,same⟩ := Finset.mem_image.mp hit
    exact SiteEnd.selected.inj same ▸ in_
  obtain ⟨_,_,contra⟩ := Finset.mem_image.mp hit
  contradiction

theorem RayTable.survey (a : RayTable st w₁) (v : Sourced index) :
    Direct.Junction.Memory w₁.heap land.post.loc deck.model.table stationary_ ∧
    w₁.reg 5=.nil ∧ w₁.reg 19=.scalar 0 ∧
    Bands.Beam.Survey w₁.heap stationary_ addr_ deck.model.table (w₁.reg 60)
      chosen.part.live cert.stream.initial cert.stream.raw .nil (w₁.reg 134) := by
  have pin (i : Reg) (lt : i.val<127) :=
    (a.initial.regs _ lt).trans (st.pin i (by omega))
  have nil_ := (pin 5 (by decide)).trans ((chosen.ports 5 (by decide)).trans
    ((land.result.ports _ (by decide)).trans land.result.input.null))
  have zero := (pin 19 (by decide)).trans ((chosen.ports 19 (by decide)).trans
    ((land.result.ports _ (by decide)).trans land.result.input.zero))
  exact ⟨Bands.Beam.memory_grows st.stationary a.growth,nil_,zero,
    a.sites.survey (a.links v) (.inl ⟨rfl,(pin 60 (by decide)).trans chosen.first⟩)⟩

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
