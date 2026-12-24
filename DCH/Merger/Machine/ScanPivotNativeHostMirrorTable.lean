module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorDyePacket
import Mathlib.Tactic

/-! Relocate all source handles and their occurrence groups. This is a proof of the physical lookup invariant for an arbitrary injective placement, including private handles. -/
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

def group (φ : Names) : Alignment.Group → Alignment.Group
  | .left p => .left (cell φ p)
  | .right p => .right (cell φ p)
  | .both p q => .both (cell φ p) (cell φ q)

def item (φ : Names) (e : Item) : Item := ⟨group φ e.group,φ e.addr⟩

theorem primary (φ : Names) (e : Item) :
    (item φ e).group.primary.point=e.group.primary.point := by
  cases e with
  | mk g i => cases g <;> rfl

theorem owners (φ : Names) (x : Alignment.Group) (d : Bool) :
    (group φ x).owners.atSide d=(x.owners.atSide d).map (cell φ) := by
  cases x <;> cases d <;> rfl

theorem sides_relocated (φ : Names) (es : List Item) (d : Bool) :
    (es.map (item φ)).filterMap (fun e => e.group.owners.atSide d)=
      (es.filterMap (fun e => e.group.owners.atSide d)).map (cell φ) := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    have eq : (item φ x).group.owners.atSide d=(x.group.owners.atSide d).map (cell φ) :=
      owners _ _ _
    cases cache : x.group.owners.atSide d <;> simp [eq,cache,ih]

theorem points_relocated (φ : Names) (es : List Item) :
    (es.map (item φ)).map (fun e => e.group.primary.point)=es.map (fun e => e.group.primary.point) := by
  rw [List.map_map]
  exact List.map_eq_map_iff.mpr (fun _ _ => primary φ _)

theorem address_relocated (φ : Names) (es : List Item) :
    (es.map (item φ)).map Item.addr=(es.map Item.addr).map φ := by
  rw [List.map_map,List.map_map];rfl

theorem locate_relocated (φ : Names) (old : SharedHandle.Creation.Ready a I dir l r A B es)
    (mem : p∈(A++B).map Cell.point) :
    locate (es.map (item φ)) p=φ (locate es p) := by
  obtain ⟨e,he,pt,_⟩ := old.item mem
  have nd := old.points
  have fresh : ((es.map (item φ)).map fun e => e.group.primary.point).Nodup := by
    rw [points_relocated];exact nd
  rw [←pt,locate_mem nd he,←primary φ e,locate_mem fresh (List.mem_map_of_mem he)]
  rfl

theorem ids_relocated (φ : Names) (A B : List Cell) :
    addresses (A.map (cell φ)) (B.map (cell φ))=(addresses A B).map φ := by
  unfold Alignment.addresses
  rw [←List.map_append,List.map_map,List.map_map];rfl

theorem reserved_relocated (φ : Names) (old : Reserved dir l r A B) :
    Reserved (φ dir) (φ l) (φ r) (A.map (cell φ)) (B.map (cell φ)) := by
  have eq : (A.map (cell φ)++B.map (cell φ)).map Cell.base=((A++B).map Cell.base).map φ := by
    rw [←List.map_append,List.map_map,List.map_map];rfl
  rw [Reserved,ids_relocated,eq,←List.map_append]
  exact List.disjoint_map φ.injective old

end Mirror

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
