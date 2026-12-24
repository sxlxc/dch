module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorEntryRun
import Mathlib.Tactic

/-! A changing mark of the exclusive caller is a genuine interior deletion with a new disjoint pair of sides in the encoded carrier. -/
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
theorem geometry (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (legal : LegalReplace I d p L) (gone : p∉L) :
    LegalReplace pad_ d tip_ data_ ∧ tip_∉((pad_).replace d tip_ data_).points ∧
      exclusive pad_ ∧ exclusive ((pad_).replace d tip_ data_) := by
  obtain ⟨valid,skip⟩ := encoded state fits fit ok dis legal gone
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
  have before := (old.geometry c.cover).2
  have next := (after.geometry c.cover).2
  rw [←c.cover.commute old.within form.legal.present] at next
  rw [←Labelled.mapped] at next
  rw [←st.ready.1] at before next
  obtain ⟨_,ready⟩ := (show v₀.core.raw.store.model.Valid from st.ready.2.1).bridge.ready
  have away : tip_∉(pad_).side (!d) := fun m => by
    have bad := Bordered.owner before valid.present m
    cases d <;> contradiction
  exact ⟨valid,absent ready valid skip away,before,next⟩

theorem coded_packet (eq : c.code.send=Tie.image δ)
    (packet : Packet D caller.heap L (caller.reg 1)) (d : Bool) :
    ∃t xs,(Dye.make δ d).Runs caller t (283*L.length+10) (caller.size+2*L.length) ∧
      Dye.Private caller t (L.map (c.code.cell ∅ d)) xs := by
  obtain ⟨t,xs,run,w⟩ := Dye.make_runs δ d packet
  refine ⟨t,xs,run,?_⟩
  rw [Tie.Coding.cell,eq]
  exact w

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
