module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCall
import Mathlib.Tactic

/-! Enter the real 192-register Remove program. The caller keeps the public handle, packet and compact root in three extra registers. All scratch registers are unrestricted. -/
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

abbrev Wide := PointerMachine.Store 195 9
abbrev Big := Routine 195 9
abbrev Sheet := Script 195 9

def save : Sheet := ops [.assignment (.copy 0 192),.assignment (.copy 1 193),
  .assignment (.copy 9 194),.assignment (.copy 2 0)]

def send (d : Bool) : Big := .seq 0 (save.code 0) ((startRemove d).bank 3)

def shelve (m : Wide) : Wide :=
  (((m.put 192 (m.reg 0)).put 193 (m.reg 1)).put 194 (m.reg 9)).put 0 (m.reg 2)

def posted (m : Local) (α : Fin 185 → Word) := (shelve (m.extend α)).base (R:=192) (K:=3)
def saved (m : Local) (α : Fin 185 → Word) := (shelve (m.extend α)).extra (R:=192) (K:=3)

def sendTime (d : Bool) := save.cost+1+(22+Capture.removeCost d)

theorem send_runs (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (fit : (target_).points⊆c.domain) (ok : I.Legal) (dis : exclusive I)
    (legal : LegalReplace I d p L) (gone : p∉L)
    (v : View heap_ φ m₀.heap) (arg : m₀.reg 2=.ptr bound_)
    (α : Fin 185 → Word) (xs : List Cell) :
    ∃t mk,(send d).Runs (m₀.extend α) (t.extend (saved m₀ α)) (sendTime d) (m₀.size+4) ∧
      Held hidden_ φ d tip_ data_ xs (posted m₀ α) t mk := by
  have save_ : save.exec (m₀.extend α)=some (shelve (m₀.extend α)) := rfl
  obtain ⟨t,mk,run,held⟩ := direct_remove (entry:=posted m₀ α)
    state fits fit ok dis legal gone v arg xs
  have act := (startRemove d).bank_runs (saved m₀ α) run
  unfold posted saved at act
  rw [PointerMachine.Store.extend_base] at act
  have ready := (save.sound 0 save_).1
  have both := Routine.seq_runs 0 ready act
  exact ⟨t,mk,both.mono le_rfl (max_le (Nat.le_add_right _ _) le_rfl),held⟩

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
