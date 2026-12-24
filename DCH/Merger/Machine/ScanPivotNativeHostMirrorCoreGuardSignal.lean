module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreGuardTransfer
import Mathlib.Tactic

/-! Read the two incident equality words through the retained pivot room and then load the outward heads from the actual source neighbors. All operations are pointer reads on this same heap. -/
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

def signals : BridgeCode.Code := .seq (load 49 8 56) <| .seq (load 56 4 50) (load 56 5 51)
def heads : Routine 192 9 := .seq 5 (signals.code 5) (GuardFingers.loadPair.code 5)

theorem Directory.heads (index : Directory deck) (land : Landing deck p L after)
    (valid : manager.Valid) (legal : LegalReplace I d p L) :
    ∃w,Core.heads.Runs after w 17 after.size ∧ w.heap=after.heap ∧
      (∀g z,Capture.chosen land.post.view g=some z →
        WorkingGuard.Access whole_ (deck.node index.addr) w z.1 g) ∧
      (∀i : Reg,i∉[50,51,56,57] → w.reg i=after.reg i) ∧ w.reg 5=.nil := by
  obtain ⟨r,b,arg,read_,slots_⟩ := index.book land
  let word_ g := BridgeCode.name (deck.incident index.addr p g)
  let a := after.put 56 (.ptr b)
  let u := a.put 50 (word_ false)
  let v := u.put 51 (word_ true)
  have one : (load 49 8 56 : BridgeCode.Code).exec after=some a := read_exec arg read_
  have two : (load 56 4 50 : BridgeCode.Code).exec a=some u :=
    read_exec (show a.reg 56=.ptr b from rfl) (slots_ false)
  have three : (load 56 5 51 : BridgeCode.Code).exec u=some v :=
    read_exec (show u.reg 56=.ptr b from rfl) (slots_ true)
  have first : signals.exec after=some v := by simp only [signals,Script.exec,one,two,three,Option.bind_some]
  let c := Capture.nearAt land.post.guards.before land.post.guards.after_
  have mem (g : Bool) (x : Cell) (m : x∈c g) : x∈land.post.guards.before++land.post.guards.after_ := by
    cases g
    · exact List.mem_append_left _ (List.mem_of_getLast? m)
    exact List.mem_append_right _ (List.mem_of_mem_head? m)
  have ports (g : Bool) : v.reg (GuardFingers.inputReg g)=word (c g) := by
    cases g
    · exact (land.result.low_reg 7 (by decide) (by decide)).trans land.post.ports.2.2.1
    exact (land.result.low_reg 8 (by decide) (by decide)).trans land.post.ports.2.2.2.1
  have lost (g : Bool) : v.reg (GuardFingers.lostReg g)=word_ g := by cases g <;> rfl
  have nil_ : v.reg 5=.nil := (land.result.ports _ (by decide)).trans land.result.input.null
  obtain ⟨w,second,heap,ptr,info,kept⟩ :=
    GuardFingers.load_pair v (fun g => Classical.choice (index.retained land g)) c (deck.incident index.addr p) mem ports lost nil_
  have both := Routine.seq_runs 5 (signals.sound 5 first).1 second
  refine ⟨w,both.mono (by decide) (by change max after.size after.size≤_;exact max_le le_rfl le_rfl),heap,?_,?_,
    (kept _ (by decide) (by decide)).trans nil_⟩
  · intro g z h
    have slot := land.guard_slots valid legal index.addr g z h
    have saved : w.reg (WorkingGuard.lost g)=word_ g :=
      (kept (WorkingGuard.lost g) (by cases g <;> decide) (by cases g <;> decide)).trans (lost g)
    refine ⟨by rw [saved];exact slot,?_⟩
    intro zone
    have empty : (deck.incident index.addr p g).isSome=false := by
      have none_ := slot.1 zone
      cases eq : deck.incident index.addr p g
      · rfl
      rw [eq] at none_
      contradiction
    have at_ : (c g).map Cell.point=some z := (land.post.neighbors g).trans h
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨thread,idx⟩ := info g x hx
    have dst := ptr g empty
    rw [GuardFingers.suffix,hx] at dst
    exact ⟨_,dst,thread,idx⟩
  intro i ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  exact (kept _ ne.2.2.1 ne.2.2.2).trans ((Function.update_of_ne ne.2.1 ..).trans
    ((Function.update_of_ne ne.1 ..).trans (Function.update_of_ne ne.2.2.1 ..)))

end Core

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
