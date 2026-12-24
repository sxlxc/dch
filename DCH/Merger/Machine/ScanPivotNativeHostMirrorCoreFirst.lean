module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreCarry
import Mathlib.Tactic

/-! First call from the represented source, without any clip-table premise. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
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



open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)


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

open ClippedLookup Overlay ApplyShortcuts SpliceView

local notation "initial_" => List.toFinset (Inputs.side I d)
local notation "fixed_" => List.toFinset (Inputs.side I (!d))
local notation "nextSide_" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
local notation "occupied_" => (footprint home_ lh_ rh_ al_ br_ handles_)
variable {H : Finset Shortcut} {marks : List MarkedVertex}

open EqualityIndex BridgeCode.CertificateDifference

variable {manager : Direct.Active I}

namespace Shortcuts

/-- Installation and the first physical call through both retained
clipped wings. The side, replacement packet, and argument are given
after the shared clip tables have been built. -/
theorem first (eq : c.code.send=Tie.image δ)
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (dis : exclusive I)
    (base : Housing c v₀ φ D dir l r A B I start h)
    (res : Mirror.Resident hidden_ φ h) :
    ∃k cost,∃b : Bank c v₀ φ h k cost,
      cost≤771*(I.left.length+I.right.length)+12430 ∧
      k.keys.card≤h.keys.card+9*(I.left.length+I.right.length)+144 ∧
      ∀(d : Bool) (p : Point) (L : List Point), (I.replace d p L).points⊆c.domain →
        LegalReplace I d p L → p∉L → ∀s : Local,∀ex : Merger.Physical.Extends k s.heap,
        s.reg 0=.ptr (start p) → s.reg 9=.ptr dir → Packet D s.heap L (s.reg 1) →
        ∀α : Fin 185 → Word,∃u entry,
          (enter δ d).Runs (s.extend α) (entry.extend (saved u α))
            (time d L.length+18) (s.size+14*L.length+18) ∧
          At s u start p (φ (address c v₀ I p)) dir L ∧
          Nonempty (Landing (b.carry ex d) (c.code.top (c.outer.pad I) ∅ p)
            (L.map (c.code.cell ∅ d)) entry) ∧
          time d L.length+18≤(fee+18)*(1+L.length) := by
  obtain ⟨k,cost,⟨b⟩⟩ := bank_runs state fits base res
  obtain ⟨time,space⟩ := b.charge state
  refine ⟨k,cost,b,time,space,?_⟩
  intro d p L fit legal gone s ex arg root packet α
  exact enter_runs eq state fits fit dis legal gone (access (b.host ex base)) (b.carry ex d) arg root packet α

end Shortcuts

end DCH.JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Port.Host.Zip.Mirror.Core
