module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorRemove
import Mathlib.Tactic

/-! The two writes registering each public handle preserve the bridge atlas and its raw equality fields, even when the next pivot is on the other side. -/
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

theorem View.fill (state : Tagged c v₀ I name) (fits : I.points⊆c.domain)
    (dis : exclusive I) (stage : Staged w I dir l r A B loc seen)
    (lay : Detail heap_ φ w.heap) (apart : Apart heap_ φ dir l r A B loc)
    (v : View heap_ φ w.heap) (inside : ∀q∈arc,q∈I.side d)
    (e : Tied w.heap k (layout c v₀ I d φ w.heap loc) arc) : View heap_ φ k := by
  constructor
  intro i f x test rd
  have protected_ : φ i∉arc.map loc := by
    intro hit
    obtain ⟨q,m,eq⟩ := List.mem_map.mp hit
    apply (apart i (Retained.read_live rd)).2.2
    rw [←eq,←List.map_map,List.map_append,stage.left,stage.right]
    have mem := inside _ m
    exact List.mem_map_of_mem (by cases d;exact List.mem_append_left _ mem;exact List.mem_append_right _ mem)
  refine (e.frame _ _ ?_ (.inr protected_)).trans (v.get _ _ _ test rd)
  rcases test with off|⟨b,head⟩
  · exact .inl off
  right
  intro hit
  obtain ⟨q,m,eq⟩ := List.mem_map.mp hit
  change φ (Port.source c v₀ d q)=φ i at eq
  have val := lay.ptr _ _ _ (.inl rfl) head
  have scalar := (lookup state fits dis lay (Bordered.padded _ (inside _ m))).2.2.2
  simp only [Function.comp_apply] at scalar
  rw [←eq,scalar] at val
  cases Option.some.inj val

theorem View.install (v : View h φ s.heap)
    (plane : Image h φ s.heap dir l r A B loc) (e : Installed s.heap k dir head_ stop) : View h φ k := by
  constructor
  intro i f x test rd
  have ne : φ i≠dir := fun eq => (plane.apart _ (Retained.read_live rd)).1 (List.mem_cons.mpr (.inl eq))
  rw [FingerTree.Code.read,e.outside _ ne]
  exact v.get _ _ _ test rd

theorem View.extend (v : View h φ s.heap) (ext : Extends s.heap k) : View h φ k :=
  ⟨fun _ _ _ test rd => Extends.read ext (v.get _ _ _ test rd)⟩

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
