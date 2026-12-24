module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamAdjustRun
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDispatch
import Mathlib.Tactic

/-! Both physical input orientations dispatch to the ray-adjustment routine. The active branch and the deposit on creation include the same enlarged potential. -/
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

namespace Shortcuts

private theorem moved_price {w b final_ initial rate m : ℕ}
    (bill : w+b+7209*final_≤7209*initial+rate*(1+m)) :
    w+18+b+7209*final_≤7209*initial+(rate+18)*(1+m) := by
  rw [Nat.add_mul]
  omega

/-- Run the active branch, including its guard dispatch, through both shadow samples per site. -/
theorem moving_adjust_runs (eq : c.code.send=Tie.image δ)
    (e : Equipped c v₀ φ D dir l r A B I start name s.heap) (fit : (target_).points⊆c.domain)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (α : Fin 185 → Word) :
    ∃m : Local,∃deck : Deck v₀.core.raw.store φ m.heap d,∃idx : Directory deck,
    ∃u w target searched after,∃(land : Landing deck tip_ data_ after) (used : Selected idx land searched)
        (cert : Certified used),
      let work := time d L.length+268+1+WindowCharge used+1+250+1+siteCharge cert+1+(32*used.stations.length+32)+1+rayCharge cert+18
      m.heap=s.heap ∧ Sourced idx ∧
      (dispatch (adjust δ d)).Runs (s.extend α) (w.extend (saved u α)) work (s.size+14*L.length+122) ∧
      At s u start p bound_ dir L ∧ (∃st : Tested cert target,RayTable st w) ∧
      7209*deck.potential≤801*deposit (I.left.length+I.right.length) ∧
      work+cert.bill+7209*cert.potential≤7209*deck.potential+(adjustPrice+18)*(1+L.length) := by
  obtain ⟨m,heap,addr,data,home,done_⟩ := dispatch_active e legal gone arg root packet (adjust δ d) α
  obtain ⟨access,haveIdx⟩ := e.openAt m.heap (by rw [heap];exact Merger.Physical.Extends.refl _)
  obtain ⟨deck,idx,src⟩ := haveIdx d
  have items : Packet D m.heap L (m.reg 1) := by rw [heap,data];exact packet
  obtain ⟨u,w,t,searched,after,land,used,cert,run,at_,st,bill⟩ :=
    adjust_runs eq e.state e.fits fit e.dis legal gone access idx src addr home items α
  have size : m.size=s.size := by simp [PointerMachine.Store.size,heap]
  refine ⟨m,deck,idx,u,w,t,searched,after,land,used,cert,heap,src,
    (done_ _ _ _ run).mono le_rfl ?_,
    ⟨at_.heap.trans heap,at_.addr,at_.coded,at_.input.trans data,at_.home,at_.test⟩,
    st,by have := funded e.state deck;omega,moved_price bill⟩
  rw [size]
  exact max_le (by omega) le_rfl

end Shortcuts

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
