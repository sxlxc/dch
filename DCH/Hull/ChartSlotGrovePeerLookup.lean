module

public import DCH.Hull.ChartSlotGrovePeerDirectory
import Mathlib.Tactic

/-! The point recovered from a physical cache row belongs to that merger's input. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

open Merger.Physical (Base)
open JoinDelete.Physical.JoinVisibility (HullList)
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SourceSplice (Extends.read)

open Merger.Physical.SharedHandle.Alignment (Item)
variable {I : Merger.Inputs} {dir : ℕ}

open Operand.Index

theorem Anchored.source (tag : Anchored K i p) (ext : Extends H K)
    (link : Wire.word H i 2=some (.ptr dir)) (c : Wire.SourcesAt H I dir) : p∈I.points := by
  have eq := Merger.Physical.SourceSplice.Extends.read ext link
  rcases tag.2 with ⟨nil_,_⟩|⟨j,rd,ref⟩
  · cases Option.some.inj (eq.symm.trans nil_)
  obtain rfl := Word.ptr.inj (Option.some.inj (eq.symm.trans rd))
  exact ref.mem ext c

theorem Anchored.not_payload (tag : Anchored K i p) (ext : Extends H K)
    (cell : Wire.word H i 0=some (.ptr j)) : False := by
  cases Option.some.inj (tag.1.symm.trans (Merger.Physical.SourceSplice.Extends.read ext cell))

theorem ActiveRow.private_ (c : Wire.SourcesAt H I dir) (ext : Extends H K)
    (zero : ∀i∈[dir,c.l,c.r],Wire.word H i 0=some .nil)
    (empty : Wire.word H dir 2=some .nil)
    (hi : i∈c.rows) (tagged : ActiveRow K i pt) : pt∈I.points := by
  rcases tagged with ⟨tag,_⟩|tag
  · exact tag.private_ c ext zero empty hi
  simp only [Wire.SourcesAt.rows,List.mem_append] at hi
  rcases hi with (hdr|cells)|handles
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · rcases tag.2 with ⟨_,ref⟩|⟨_,ptr,_⟩
      · exact ref.mem ext c
      cases Option.some.inj (ptr.symm.trans (Merger.Physical.SourceSplice.Extends.read ext empty))
    · exact tag.source ext (c.ready.directory.parent false) c
    · exact tag.source ext (c.ready.directory.parent true) c
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp cells
    rcases List.mem_append.mp hy with a|b
    · exact (tag.not_payload ext (Merger.Physical.SourceSplice.Chain.hasPayload
        c.ready.roots.leftSource.cells a).1).elim
    exact (tag.not_payload ext (Merger.Physical.SourceSplice.Chain.hasPayload
      c.ready.roots.rightSource.cells b).1).elim
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
  obtain ⟨_,valid⟩ := (c.ready.refs e he).1
  exact (tag.not_payload ext valid.primary).elim

theorem ActiveRow.cell (tagged : ActiveRow K x.addr pt) (ext : Extends H K)
    (ch : Merger.Physical.Chain H 1 X) (hx : x∈X)
    (owner : Wire.word H x.addr 2=some (.ptr node)) : pt=x.point := by
  rcases tagged with ⟨tag,_⟩|tag
  · exact tag.located (x:=x) (chain_payload ch hx) ext
      (fun _ h => by cases Option.some.inj (h.symm.trans owner))
  exact (tag.not_payload ext (Merger.Physical.SourceSplice.Chain.hasPayload ch hx).1).elim

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
