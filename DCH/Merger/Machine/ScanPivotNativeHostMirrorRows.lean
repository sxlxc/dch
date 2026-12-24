module

public import DCH.Merger.Machine.ScanPivotNativeHostPlaced
import Mathlib.Tactic

/-! Old coded base field two may name an unperturbed caller handle. All source, atlas and header reads used by Remove are preserved under arbitrary placement. -/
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

structure View (h : Storage) (φ : Names) (k : Storage) : Prop where
  get : ∀i (j : Fin 9) w,(j≠2 ∨ ∃b,FingerTree.Code.read h i 0=some (.ptr b)) →
    FingerTree.Code.read h i j=some w → FingerTree.Code.read k (φ i) j=some (HeapFrame.word φ w)

theorem of_overlay {frame : Storage} (e : HeapFrame.Embeds φ frame h k) : View h φ k :=
  ⟨fun _ _ _ _ rd => projected_read e rd⟩

def cell (φ : Names) (x : Cell) : Cell := ⟨φ x.addr,φ x.base,x.point⟩

theorem View.payload (e : View h φ k) {x : Cell} (row : HasPayload h x) :
    HasPayload k (cell φ x) := by
  obtain ⟨rd,b,lk,x_,y_⟩ := row
  have vals (f : Fin 9) (neq : f≠2) : FingerTree.Code.read k (φ x.base) f=some (HeapFrame.word φ (b f)) :=
    e.get _ _ _ (.inl neq) (by simp [FingerTree.Code.read,lk])
  obtain ⟨r,slot,x'⟩ := FingerTree.Code.fetch (vals 0 (by decide))
  have y' := vals 1 (by decide)
  exact ⟨e.get _ _ _ (.inl (by decide)) rd,r,slot,
    by simpa [x_,HeapFrame.word,cell] using x',
    by simpa [FingerTree.Code.read,y_,slot,HeapFrame.word,cell] using y'⟩

theorem View.links (e : View h φ k) {f : Fin 9} {path : List ℕ}
    (off : f≠2) (old : SourceSplice.Links h f path .nil) : SourceSplice.Links k f (path.map φ) .nil := by
  induction path with
  | nil => trivial
  | cons a path ih =>
    refine ⟨?_,ih old.2⟩
    have rd := e.get _ _ _ (.inl off) old.1
    cases path <;> exact rd

theorem View.doubly (e : View h φ k) {path : List ℕ} (old : Doubly h path) :
    Doubly k (path.map φ) :=
  ⟨e.links (by decide) old.forward,by rw [←List.map_reverse];exact e.links (by decide) old.backward⟩

theorem View.thread (e : View h φ k) (old : Thread h i xs) :
    Thread k (φ i) (xs.map (cell φ)) := by
  have names : (xs.map (cell φ)).map Cell.addr=(xs.map Cell.addr).map φ := by
    rw [List.map_map,List.map_map];rfl
  have fw := e.links (by decide) old.forward
  refine ⟨by rw [names];exact fw,by rw [names,←List.map_reverse];exact e.links (by decide) old.backward,
    by rw [names];exact old.unique.map φ.injective,build_chain _ ?_ ?_⟩
  · rw [names];exact fw.2
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact e.payload (Chain.hasPayload old.cells hy)

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
