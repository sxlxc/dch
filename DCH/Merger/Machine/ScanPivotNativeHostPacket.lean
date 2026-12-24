module

public import DCH.Merger.Machine.ScanPivotNativeHostMount
import Mathlib.Tactic

/-! The transferred shells are disjoint from both source images. Removing their addresses preserves the resident merger, including the entire coded projection. -/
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

def Housing (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner) (ρ : ℕ → ℕ)
    (D : Physical.Directory) (dir l r : ℕ) (A B : List Cell) (J : Inputs)
    (loc : Point → ℕ) (h : Storage) :=
  Stored D dir l r A B J loc h ∧ Cache c v₀ ρ h J dir l r A B loc ∧
    ∀i∈v₀.core.raw.store.source.heap.keys,ρ i∈h.keys

theorem transfer (state : Tagged c v₀ J name) (fits : J.points⊆c.domain)
    (stage : Staged w J dir l r A B loc seen)
    (old : ∀i∈(heap_).keys,ρ i∈w.heap.keys)
    (live : ∀i∈(heap_).keys,ρ i∈t.heap.keys)
    (post : Published c v₀ ρ D dir l r A B I J d L loc w t) :
    Transfer D t.heap (I.report J) (t.reg 0) (publicTable loc t.heap)
      (Housing c v₀ ρ D dir l r A B J loc) := by
  obtain ⟨retained,cells,rep,ext,head_,chain,points,owns,free⟩ := post.packet.contents
  let ids := cells.map Cell.addr
  let k := Capture.eraseAll t.heap ids
  have lookup (i : ℕ) (off : i∉ids) : k.lookup i=t.heap.lookup i := by
    unfold k;rw [Capture.eraseAll_lookup,ite_eq_right off]
  have one : Extends retained k := by
    intro i row rd
    have off : i∉ids := fun hit => free i hit (Finmap.mem_of_lookup_eq_some rd)
    exact (lookup _ off).trans (ext _ _ rd)
  have two : Extends k t.heap := by
    intro i row rd
    unfold k at rd;rw [Capture.eraseAll_lookup] at rd
    split at rd
    · contradiction
    exact rd
  have off (i) (hi : i∈w.heap.keys) : i∉ids := fun hit => post.reserved cells head_ chain i hit hi
  have same (i) (hi : i∈w.heap.keys) (f) (z) (rd : FingerTree.Code.read t.heap i f=some z) :
      FingerTree.Code.read k i f=some z := by
    rw [FingerTree.Code.read,lookup _ (off _ hi)];exact rd
  have keep (q) (hq : q∈J.points) : loc q∈w.heap.keys := by
    have m : q∈(A++B).map Cell.point := by
      rw [List.map_append,stage.left,stage.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)
    exact Retained.read_live (stage.refs _ m).2.2.1
  have dir_ := Retained.read_live (stage.directory.header false)
  have cache : Cache c v₀ ρ k J dir l r A B loc :=
    ⟨post.mapped.lay.pass (fun i hi => same _ (old i hi)),post.mapped.apart,
      ⟨same _ dir_ _ _ post.mapped.bounds.1,same _ dir_ _ _ post.mapped.bounds.2⟩,
      fun d q hq => same _ (old _ (source_key state fits hq)) _ _ (post.mapped.front d q hq),
      fun q hq => same _ (keep _ hq) _ _ (post.mapped.back q hq)⟩
  refine ⟨k,cells,⟨⟨rep.1.extended one,fun q m n => Extends.read one (rep.2 q m n)⟩,
    cache,?_⟩,two,head_,chain,points,owns,?_⟩
  · intro i hi
    rw [Finmap.mem_keys,←Finmap.lookup_isSome,lookup _ (off _ (old _ hi))]
    exact Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (live _ hi))
  intro i hi
  simp [k,Capture.eraseAll_keys,ids,hi]

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
