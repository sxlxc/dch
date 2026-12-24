module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReusePass
import Mathlib.Tactic

/-! The public Replace prefix prepares every old station, then advances through all retained and inverted endpoints of the same phase-I pass. The backwards traversal does not allocate. -/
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

def Tested.classified (v : Tested cert target) : Prop :=
  target.reg 156=Bands.kind cert.stream.initial.current ∧
  Bands.Issued target.heap v.prior.scene.rows.addr addr_ deck.model.table chosen.part.live cert.stream.initial
    cert.array cert.stream.raw v.prior.source.heap.keys (target.reg 140) (target.reg 141) .nil (target.reg 150)

theorem Tested.correct (v : Tested cert target) : v.classified := by
  have fr := cert.fringe
  have local_ (g) (m : g∈G_) := (fr.cuts g m).shrink (Set.Subset.rfl : upperClosure fixed_⊆_) fr.shrink
  have model := RoofSite.on_domains fr.gp fr.dis local_ fr.domain
  obtain ⟨_,_,valid,_⟩ := cert.entries
  have range : chosen.i.point.1∈Set.Icc chosen.i.point.1 chosen.j.point.1 := ⟨le_rfl,chosen.part.live.order⟩
  exact ⟨v.first.trans (Bands.status_exact model cert.array (valid _ range) range cert.stream.initial),
    Bands.issued cert.stream.pass model valid addr_ v.rows⟩

namespace Shortcuts

def classify (δ : Tie.Dust) (d : Bool) : Big :=
  .seq 0 (sites δ d) (Bands.classify.bank 3)

def charge := sitesPrice+865

private theorem charge_classify {time fee b final_ start n m : ℕ}
    (front : time+b+9*final_≤9*start+fee*(1+n)) (limit : m≤26) :
    time+1+(32*m+32)+b+9*final_≤9*start+(fee+865)*(1+n) := by
  rw [Nat.add_mul]
  omega

theorem classify_runs (eq : c.code.send=Tie.image δ)
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (fit : (target_).points⊆c.domain)
    (dis : exclusive I) (legal : LegalReplace I d p L) (gone : p∉L)
    (initial : Access c v₀ φ D dir l r A B I start s.heap)
    {deck : Deck v₀.core.raw.store φ s.heap d} (idx : Directory deck) (v : Heights idx)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir) (packet : Packet D s.heap L (s.reg 1))
    (α : Fin 185 → Word) :
    ∃u target searched after,∃ (land : Landing deck tip_ data_ after) (used : Selected idx land searched)
        (cert : Certified used),
      let work := time d L.length+268+1+WindowCharge used+1+250+1+siteCharge cert+1+(32*used.stations.length+32)
      (classify δ d).Runs (s.extend α) (target.extend (saved u α)) work (s.size+14*L.length+44) ∧
      At s u start p bound_ dir L ∧ (∃st : Tested cert target,st.classified) ∧
      work+cert.bill+9*cert.potential≤9*deck.potential+charge*(1+L.length) := by
  obtain ⟨u,t,searched,after,land,used,cert,run,at_,⟨stack⟩,bill⟩ :=
    sites_runs eq state fits fit dis legal gone initial idx v.toStations arg root packet α
  obtain ⟨w,finish_,⟨st⟩⟩ := stack.tested v
  have both := Routine.seq_runs 0 run (Bands.classify.bank_runs (saved u α) finish_)
  have peak : t.size≤s.size+14*L.length+44 := run.output_size
  exact ⟨u,w,searched,after,land,used,cert,both.mono le_rfl (max_le le_rfl peak),at_,⟨st,st.correct⟩,
    charge_classify bill (cert.old_count.trans cert.stream.oldSize)⟩

end Shortcuts

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
