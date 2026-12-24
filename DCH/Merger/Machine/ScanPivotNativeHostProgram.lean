module

public import DCH.Merger.Machine.ScanPivotNativeHostBind
import Mathlib.Tactic

/-! The complete physical attachment and publication suffix. Its result contains the next-call invariant, output transfer, and exact row accounting. -/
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

def program (d : Bool) : Routine 10 9 := .seq 0 (attach d) complete

structure Published (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (ρ : ℕ → ℕ)
    (D : Physical.Directory) (dir l r : ℕ) (A B : List Cell)
    (I J : Inputs) (d : Bool) (L : List Point)
    (loc : Point → ℕ) (w : Memory) (t : Local) : Prop where
  size : t.size=w.heap.keys.card+(I.report J).length
  next : Stored D dir l r A B J loc t.heap
  mapped : Cache c v₀ ρ t.heap J dir l r A B loc
  valid : (publicTable loc t.heap).Valid J
  output : ((I.report J).map loc).map (peek t.heap)=(I.report J).map some
  packet : Transfer D t.heap (I.report J) (t.reg 0) (publicTable loc t.heap)
    (Stored D dir l r A B J loc)
  frame : ∀i∈w.heap.keys,i∉J.visible.map loc → i∉L.map loc →
    i∉L.map (ρ ∘ source c v₀ d) → t.heap.lookup i=w.heap.lookup i
  reserved : ∀xs : List Cell,t.reg 0=head xs → Chain t.heap 1 xs → ∀i∈xs.map Cell.addr,i∉w.heap.keys

theorem program_runs (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (state : Tagged c v₀ target_ name) (fit : (target_).points⊆c.domain)
    (partial_ : Partial c v₀ ρ w.heap target_ dir l r A B loc L)
    (shape : cells d A B=pre++xs++post) (points : xs.map Cell.point=L)
    (prior : w.regs 7=ptr (lastAddr pre)) (after : w.regs 8=ptr (headAddr post)) :
    ∃t,(program d).Runs ⟨w.regs,w.heap⟩ t (16*L.length+86*(fresh_).length+127)
      (w.heap.keys.card+(fresh_).length) ∧
      Published c v₀ ρ D dir l r A B I target_ d L loc w t := by
  obtain ⟨a,first,tied,reg,guard,cache⟩ :=
    bind state fit dis snap.staged partial_ shape points prior after snap.nil_
  have snap' := post_snap tied guard reg snap
  obtain ⟨t,run,done_,back,held⟩ := complete_runs snap' legal missing dis state fit cache.lay.toPlane
    cache.front cache.bounds (fun _ _ m => cache.back _ (Tie.visible_point m))
  have size : a.heap.keys=w.heap.keys := tied.keys
  have total := Routine.seq_runs 0 first run
  dsimp only at total
  rw [size] at total
  refine ⟨t,total.mono (by omega) (by omega),
    ⟨?_,done_.next,cache.finish state fit snap'.staged done_ back,done_.valid,done_.output,
      done_.packet,?_,?_⟩⟩
  · rw [done_.size];exact congrArg (·+(fresh_).length) (congrArg Finset.card size)
  · intro i live vis front off
    exact (done_.frame _ (show i∈a.heap.keys by rwa [size]) vis).trans (tied.off live off front)
  intro xs first chain i hit
  rw [←size];exact held _ first chain i hit

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
