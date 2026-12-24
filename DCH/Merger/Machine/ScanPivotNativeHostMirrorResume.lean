module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorSend
import Mathlib.Tactic

/-! Restore the compact frame from a banked core call. The core only needs to update the raw carrier and preserve caller-owned rows. It need not track the compact argument registers. -/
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

def loadCaller : Sheet := ops [.assignment (.copy 192 0),.assignment (.copy 193 1),.assignment (.copy 194 9)]
def overwrite (v : Wide) : Wide :=
  ((v.put 0 (v.reg 192)).put 1 (v.reg 193)).put 9 (v.reg 194)
def recover (v : Mem) (m₀ : Local) (α : Fin 185 → Word) : Local :=
  (overwrite (v.extend (saved m₀ α))).base (R:=10) (K:=185)
def finish (P : Routine 192 9) (d : Bool) : Big :=
  .seq 0 (P.bank 3) (.seq 0 (loadCaller.code 0) ((edit d).bank 185))

structure Published (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (v₁ : Bordered.State c.inner) (φ : Names) (D : Physical.Directory)
    (s : Local) (t : Mem) (dir l r : ℕ) (A B : List Cell) (I : Inputs) (loc : Point → ℕ)
    (L : List Point) : Prop where
  coded : Image v₁.store.source.heap φ t.heap dir l r A B loc
  frame : Kept s.heap t.heap dir l r A B I loc
  scalar : ∀i x,FingerTree.Code.read v₀.core.raw.store.source.heap i 0=some (.scalar x) →
    i∈v₁.store.source.heap.keys → FingerTree.Code.read t.heap (φ i) 2=FingerTree.Code.read s.heap (φ i) 2
  valid : Packet D t.heap L (s.reg 1)

theorem resumed (data : Published c v₀ raw.state φ D s after dir l r A B I start L)
    (ports : At s m₀ start p bound_ dir L) (α : Fin 185 → Word) :
    CoreReturn c v₀ raw.state φ D s (recover after m₀ α) dir l r A B I start p L :=
  ⟨data.coded,data.frame,data.scalar,ports.addr,ports.home,
    by change Packet D after.heap L (m₀.reg 1);rw [ports.input];exact data.valid⟩

theorem finish_runs (α : Fin 185 → Word)
    (last : P₁.Runs entry after work peak)
    (done_ : (edit d).Runs (recover after m₀ α) t i j) :
    ∃γ : Fin 185 → Word,(finish P₁ d).Runs (entry.extend (saved m₀ α)) (t.extend γ)
      (work+1+(loadCaller.cost+1+i)) (max peak j) := by
  let v := after.extend (saved m₀ α)
  let γ := (overwrite v).extra (R:=10) (K:=185)
  have load_ : loadCaller.exec v=some (overwrite v) := rfl
  have exec := (edit d).bank_runs γ done_
  unfold recover at exec
  dsimp only [γ,v] at exec
  rw [PointerMachine.Store.extend_base] at exec
  have first := P₁.bank_runs (saved m₀ α) last
  have second := Routine.seq_runs 0 (loadCaller.sound 0 load_).1 exec
  have low : v.size≤peak := last.output_size
  exact ⟨γ,(Routine.seq_runs 0 first second).mono le_rfl (by omega)⟩

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
