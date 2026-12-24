module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardCertificate
import Mathlib.Tactic

/-! The public pointer program through both working guard registers. The proof records the two-phase certificate and potential corresponding to its chosen interval. -/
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
theorem positioned (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (legal : LegalReplace I d p L) (gone : p∉L) :
    GeneralPosition ((pad_).replace d tip_ data_).points := by
  obtain ⟨_,_,st,_⟩ := state
  have step := c.bracket.edit fits fit legal
  have fresh := Specialized.allowed fit legal.result
  rw [←c.bracket.commute fits legal.present L] at fresh
  have form := Labelled.patch_form c.code (Specialized.allowed fits ok) (Tie.Flags.empty _) step fresh gone
  have lead := Bordered.owner (unique fits dis)
    (Tie.leader_mem ∅ (Tie.side_in step.present)) step.present
  have prep : Tie.prepare src_ ∅ d p=∅ := by rw [Tie.prepare,ite_eq_left lead]
  rw [prep] at form
  have after := form.now.domain c.code (Tie.retire ∅ d p)
  rw [←form.effect] at after
  have old := form.old.domain c.code ∅
  have next := (after.geometry c.cover).1
  rw [←c.cover.commute old.within form.legal.present] at next
  rw [←Labelled.mapped] at next
  rw [st.ready.1]
  exact next

namespace Shortcuts

def select (δ : Tie.Dust) (d : Bool) : Big :=
  .seq 0 (enter δ d) (seek.bank 3)

def price := fee+2500020

private theorem schedule (t : ℕ) : t+18+1+249 ≤ t+268 := by omega

private theorem budget_sum {t b cost prior rate n : ℕ}
    (first : t+18≤(rate+18)*(1+n))
    (second : 249+b+cost≤prior+2500000*(1+n)) :
    t+268+b+cost ≤ prior+(rate+2500020)*(1+n) := by
  rw [Nat.add_mul] at first ⊢
  omega

theorem select_runs (eq : c.code.send=Tie.image δ)
    (state : Tagged c v₀ I name) (fits : I.points⊆c.domain) (fit : (target_).points⊆c.domain)
    (dis : exclusive I) (legal : LegalReplace I d p L) (gone : p∉L)
    (initial : Access c v₀ φ D dir l r A B I start s.heap)
    {deck : Deck v₀.core.raw.store φ s.heap d} (index : Directory deck)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (α : Fin 185 → Word) :
    ∃u searched after, ∃ (land : Landing deck tip_ data_ after) (used : Selected index land searched)
        (cert : Certified used),
      (select δ d).Runs (s.extend α) (searched.extend (saved u α))
        (time d L.length+268) (s.size+14*L.length+18) ∧
      At s u start p bound_ dir L ∧
      time d L.length+268+cert.bill+cert.potential ≤ deck.potential+price*(1+L.length) := by
  have ok := initial.1.1.index.choose_spec.legal
  have gp := positioned state fits fit ok dis legal gone
  obtain ⟨step,_,ex,now⟩ := geometry state fits fit ok dis legal gone
  obtain ⟨u,t,call,at_,⟨land⟩,budget⟩ := enter_runs eq state fits fit dis legal gone initial deck arg root packet α
  obtain ⟨_,_,st,_⟩ := state
  have core : v₀.core.raw.store.Valid := st.ready.2.1
  obtain ⟨v,last,⟨used⟩⟩ := index.seek_runs land core step
  obtain ⟨cert⟩ := used.certified core step ex gp now
  have full := Routine.seq_runs 0 call (seek.bank_runs (saved u α) last)
  have peak : t.size≤s.size+14*L.length+18 := call.output_size
  refine ⟨u,v,t,land,used,cert,full.mono (schedule _) (max_le le_rfl peak),at_,?_⟩
  have paid := cert.bound
  rw [List.length_map] at paid
  exact budget_sum budget paid

end Shortcuts

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
