module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowAdjust
import Mathlib.Tactic

/-! The compact caller, source splice, clipping, guard selection and both outward alignment scans run as one PM program. The same phase tape pays for the physical cursor visits, including the stops. -/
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

theorem Certified.window_cost (v : Certified chosen) :
    WindowCharge chosen≤4*v.bill+45*L.length+166 := by
  have len := chosen.box.middle_le.1
  have md := land.result.width
  unfold WindowCharge Bands.fee Certified.bill entryWork Buffer.materialize
  omega

namespace Shortcuts

def window (δ : Tie.Dust) (d : Bool) : Big :=
  .seq 0 (select δ d) ((Bands.readWindow d).bank 3)
def windowPrice := price+10000300

private theorem window_bound {time fee m w b final_ start n : ℕ}
    (front : time+b+final_≤start+fee*(1+n))
    (window : m≤4*b+45*n+166)
    (used : 249+b+final_≤start+2500000*(1+n)) (sum : w=time+1+m) :
    w+b+5*final_≤5*start+(fee+10000300)*(1+n) := by
  rw [Nat.add_mul]
  omega

theorem window_runs (eq : c.code.send=Tie.image δ)
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (fit : (target_).points⊆c.domain)
    (dis : exclusive I) (legal : LegalReplace I d p L) (gone : p∉L)
    (initial : Access c v₀ φ D dir l r A B I start s.heap)
    {deck : Deck v₀.core.raw.store φ s.heap d} (idx : Directory deck)
    (v : StoredGuards idx) (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (α : Fin 185 → Word) :
    ∃u target searched after,∃ (land : Landing deck tip_ data_ after) (used : Selected idx land searched)
        (cert : Certified used),
      let work := time d L.length+268+1+WindowCharge used
      (window δ d).Runs (s.extend α) (target.extend (saved u α)) work (s.size+14*L.length+18) ∧
      At s u start p bound_ dir L ∧ Nonempty (Rows used target) ∧
      work+cert.bill+5*cert.potential≤5*deck.potential+windowPrice*(1+L.length) := by
  obtain ⟨u,searched,after,land,used,cert,run,at_,bill⟩ :=
    select_runs eq state fits fit dis legal gone initial idx arg root packet α
  obtain ⟨step,_⟩ := geometry state fits fit initial.1.1.index.choose_spec.legal dis legal gone
  obtain ⟨w,aligned,rows⟩ := used.read_window step v
  have both := Routine.seq_runs 0 run ((Bands.readWindow d).bank_runs (saved u α) aligned)
  have peak : searched.size≤s.size+14*L.length+18 := run.output_size
  refine ⟨u,w,searched,after,land,used,cert,both.mono le_rfl (max_le le_rfl peak),at_,rows,?_⟩
  have upper := cert.bound
  have cost := cert.window_cost
  rw [List.length_map] at upper cost
  exact window_bound bill cost upper rfl

end Shortcuts

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
