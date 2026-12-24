module

public import DCH.Merger.Machine.ScanPivotNativeHostRoute
import Mathlib.Tactic

/-! A field-level frame transports the compact representation through an unrelated update on the same heap. It suffices to preserve the three boundary fields on each compact handle. -/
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

structure Frame (h k : Storage) (dir l r : ℕ) (A B : List Cell) (loc : Point → ℕ) : Prop where
  source : SourceFrame h k dir l r A B loc
  flags : ∀q∈(A++B).map Cell.point,∀u : Fin 9,u∈[1,5,6] →
    FingerTree.Code.read k (loc q) u=FingerTree.Code.read h (loc q) u

theorem Frame.stored (e : Frame h k dir l r A B loc)
    (old : Stored D dir l r A B I loc h) : Stored D dir l r A B I loc k := by
  obtain ⟨reg,v⟩ := old.1.index
  have pending : Staged ⟨reg,h⟩ I dir l r A B loc I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  have s' := SourceFrame.staged pending e.source
  have item (i) (m : i∈I.visible.map loc) (f : Fin 9) (hf : f∈[1,5,6]) :
      FingerTree.Code.read k i f=FingerTree.Code.read h i f := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    exact e.flags q (pending.mem_visible hq) f hf
  exact ⟨⟨⟨reg,s'.legal,s'.roots,s'.directory,s'.left,s'.right,s'.shells,s'.reserved,s'.unique,s'.separate,
    s'.privateHeaders,s'.refs⟩,old.1.bases,
    ⟨old.1.neighbors.forward.copy (fun _ m => item _ m _ (by decide)),
      old.1.neighbors.backward.copy (fun _ m => item _ (List.mem_reverse.mp m) _ (by decide))⟩,
    fun q hv => by
      obtain ⟨z,read_,spec⟩ := old.1.bridges _ hv
      exact ⟨z,(e.flags q (pending.mem_visible hv) _ (by decide)).trans read_,spec⟩⟩,
    fun q m hidden => (e.flags q (Memo.stage_in pending m) _ (by decide)).trans (old.2 _ m hidden)⟩

theorem Tied.retained (act : Tied h k f arc) (guard : Protected f arc dir l r A B loc) :
    Frame h k dir l r A B loc :=
  ⟨act.source guard,fun _ _ u hu => act.frame _ u
    (.inl (by fin_cases u <;> first | decide | simp at hu))
    (.inl (by fin_cases u <;> first | decide | simp at hu))⟩

def stage_at (s : Local) : Memory := ⟨s.reg,s.heap⟩
theorem staged (old : Stored D dir l r A B I loc s.heap) (root : s.reg 9=.ptr dir) :
    Staged (stage_at s) I dir l r A B loc I.visible := by
  obtain ⟨_,v⟩ := old.1.index
  exact ⟨v.legal,⟨root,v.roots.2,v.roots.3,v.roots.4,v.roots.5⟩,
    v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
    v.privateHeaders,v.refs,fun _ _ => id⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
