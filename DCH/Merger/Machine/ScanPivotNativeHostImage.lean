module

public import DCH.Merger.Machine.ScanPivotNativeHostFrame
import Mathlib.Tactic

/-! The coded phase is required to frame the old compact image, its packet, and field two of every surviving coded base. This obligation mentions neither output order nor repaired bridges. -/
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

structure Image (base : Storage) (ρ : ℕ → ℕ) (s : Storage) (dir l r : ℕ)
    (A B : List Cell) (loc : Point → ℕ) : Prop where
  lay : Detail base ρ s
  apart : Apart base ρ dir l r A B loc
  live : ∀i∈base.keys,ρ i∈s.keys

theorem Image.separate {base : Storage} (e : Image base ρ a.heap dir l r A B loc)
    (ready : SharedHandle.Creation.Ready a I dir l r A B es)
    (align_ : ∀q∈(A++B).map Cell.point,locate es q=loc q) :
    Separate base ρ a.heap dir l r A B es := by
  refine ⟨e.lay,fun i hi => ⟨e.live _ hi,?_⟩⟩
  obtain ⟨front,src,lst⟩ := e.apart i hi
  intro m
  rcases List.mem_append.mp m with known|added
  · exact (List.mem_append.mp known).elim front src
  obtain ⟨entry,he,id⟩ := List.mem_map.mp added
  obtain ⟨_,valid⟩ := (ready.refs entry he).1
  obtain ⟨d,x,own,_⟩ := valid.owned
  have cell : x∈cells d A B := by
    rw [cells,←ready.side]
    exact List.mem_filterMap.mpr ⟨_,he,own⟩
  have p := (valid.rows _ _ own).1
  apply lst
  refine List.mem_map.mpr ⟨x,Retained.side_in cell,?_⟩
  rw [Function.comp_apply,←align_ _ (List.mem_map_of_mem (Retained.side_in cell)),p,
    locate_mem ready.points he,id]

structure Kept (h k : Storage) (dir l r : ℕ) (A B : List Cell)
    (I : Inputs) (loc : Point → ℕ) : Prop where
  frame : Frame h k dir l r A B loc
  header : ∀f : Fin 9,f=1 ∨ f=7 → FingerTree.Code.read k dir f=FingerTree.Code.read h dir f
  handle : ∀q∈I.points,FingerTree.Code.read k (loc q) 7=FingerTree.Code.read h (loc q) 7

structure CoreReturn (c : Specialized.Setting) (v₀ : Labelled.Manager c.inner)
    (v₁ : Bordered.State c.inner) (ρ : ℕ → ℕ) (D : Physical.Directory)
    (s t : Local) (dir l r : ℕ) (A B : List Cell) (I : Inputs) (loc : Point → ℕ)
    (p : Point) (L : List Point) : Prop where
  numeric : Image v₁.store.source.heap ρ t.heap dir l r A B loc
  outer : Kept s.heap t.heap dir l r A B I loc
  scalar : ∀i x,FingerTree.Code.read v₀.core.raw.store.source.heap i 0=some (.scalar x) →
    i∈v₁.store.source.heap.keys → FingerTree.Code.read t.heap (ρ i) 2=FingerTree.Code.read s.heap (ρ i) 2
  arg : t.reg 0=.ptr (loc p)
  root : t.reg 9=.ptr dir
  packet : Packet D t.heap L (t.reg 1)

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
