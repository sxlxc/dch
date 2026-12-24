module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBackRead
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamStart
import Mathlib.Tactic

/-! All arguments of the paired ray scan are resident in the classified state. The selected backlinks come from the same merger setup and survive the caller's edit and descriptor writes. -/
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


theorem Tested.anchors (st : Tested cert target) (v : Sourced index)
    (z : prior_) (m : z∈chosen.i::chosen.part.live.records) :
    Bands.Beam.BackedAt target.heap addr_ z := by
  have member : z∈endNames_ := by
    rcases List.mem_cons.mp m with rfl|mem
    · exact chosen.left.record
    exact chosen.part.indexed z mem
  intro a eq
  subst z
  apply st.selected v
  rcases Finset.mem_union.mp member with hit|hit
  · obtain ⟨b,in_,same⟩ := Finset.mem_image.mp hit
    exact SiteEnd.selected.inj same ▸ in_
  obtain ⟨_,_,contra⟩ := Finset.mem_image.mp hit
  contradiction

theorem Tested.clipped (st : Tested cert target) :
    Bands.Thread target.heap (UpperChain roof_) st.prior.scene.rows.addr := by
  have th : Bands.Thread st.prior.source.heap (UpperChain roof_) st.prior.scene.rows.addr :=
    st.prior.scene.heap ▸ st.prior.scene.rows.found.thread
  apply th.grows
  refine ⟨?_,?_⟩
  · rw [st.protected_.keys]
    exact st.prior.grows.1
  intro i mem f
  exact (st.protected_.read _ _ (.inl mem)).trans (st.prior.grows.2 _ mem _)

theorem Tested.pin (st : Tested cert target) (i : Reg) (lt : i.val<140) :
    target.reg i=searched.reg i := by
  have ne (k : Reg) (hi : 140≤k.val) : i≠k := fun e => (lt.trans_le hi).ne (congrArg Fin.val e)
  exact (st.ports i (by omega)).trans ((st.prior.regs i (by omega)
    (by simp [ne 140 (by decide),ne 141 (by decide),ne 142 (by decide)])).trans
      ((st.prior.scene.regs i (by omega)).trans (st.prior.scene.rows.held i (by omega))))

def rayCharge (_cert : Certified chosen) :=
  Bands.Beam.cost (UpperChain (discretize ((I.replace d p L).side d).toFinset deck.model.G)) chosen.part.live+32

theorem Certified.ray_cost (v : Certified chosen) : rayCharge v≤800*v.bill := by
  obtain ⟨P,Q,eq,_,_,low,high,_⟩ := land.clip.clip.cursor.collect_spec chosen.interval (upperChain_increasing roof_)
  let test := fun p : Point => decide (p.1∈Set.Ioo chosen.i.point.1 chosen.j.point.1)
  have left : P.countP test=0 := List.countP_eq_zero.mpr
    (fun p m h => (of_decide_eq_true h).1.not_ge (low p m))
  have right : Q.countP test=0 := List.countP_eq_zero.mpr
    (fun p m h => (high p m).asymm (of_decide_eq_true h).2)
  have small : openColumns (UpperChain roof_) chosen.i.point.1 chosen.j.point.1≤chosen.box.middle.length := by
    change List.countP test (UpperChain roof_)≤_
    rw [eq,List.countP_append,List.countP_append,left,right,Nat.zero_add,Nat.add_zero]
    exact List.countP_le_length
  obtain ⟨_,sz,_⟩ := v.entries
  have bound := v.sites_cost
  simp only [siteCharge,Bands.feeAt,Selected.stations,List.length_map] at bound
  unfold rayCharge Bands.Beam.cost
  omega

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
