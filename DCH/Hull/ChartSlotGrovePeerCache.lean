module

public import DCH.Hull.ChartSlotGrovePeerMounted
import Mathlib.Tactic

/-! Every private row of a merger with an exposed point identifies one of its inputs, including the header for an empty side. -/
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

theorem directing (c : Wire.SourcesAt H I dir) (hit : p∈I.visible) :
    ∃q∈I.points,Directs H dir q := by
  have mem := upperVertices_subset _ (mem_upperChain.mp hit)
  change p∈I.left.toFinset ∪ I.right.toFinset at mem
  rw [←c.ready.left,←c.ready.right,Finset.mem_union,List.mem_toFinset,List.mem_toFinset] at mem
  have aux {node X} (th : Thread H node X) (hp : p∈X.map Merger.Physical.Cell.point)
      (edge : Wire.word H dir 3=some (.ptr node) ∨ Wire.word H dir 4=some (.ptr node)) :
      ∃q∈I.points,Directs H dir q := by
    cases X with
    | nil => cases hp
    | cons x xs =>
      have tag : Directs H dir x.point := ⟨_,edge,x.addr,Wire.thread_head th,
        chain_payload th.cells List.mem_cons_self⟩
      exact ⟨_,tag.mem (Extends.refl _) c,tag⟩
  exact mem.elim (fun h => aux c.ready.roots.leftSource h (.inl c.ready.roots.leftHeader))
    (fun h => aux c.ready.roots.rightSource h (.inr c.ready.roots.rightHeader))

theorem private_active (c : Wire.SourcesAt H I dir) (ex : Extends H K)
    (zero : ∀i∈[dir,c.l,c.r],Wire.word H i 0=some .nil)
    (empty : Wire.word H dir 2=some .nil) (hit : p∈I.visible)
    (hi : i∈c.rows) : ∃q∈I.points,ActiveRow K i q := by
  simp only [Wire.SourcesAt.rows,List.mem_append] at hi
  rcases hi with (hdr|cells)|handles
  · obtain ⟨q,hq,ref⟩ := directing c hit
    refine ⟨q,hq,.inr ⟨Merger.Physical.SourceSplice.Extends.read ex (zero i hdr),?_⟩⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hdr
    rcases hdr with rfl|rfl|rfl
    · exact .inl ⟨Merger.Physical.SourceSplice.Extends.read ex empty,ref.more ex⟩
    · exact .inr ⟨dir,Merger.Physical.SourceSplice.Extends.read ex (c.ready.directory.parent false),ref.more ex⟩
    exact .inr ⟨dir,Merger.Physical.SourceSplice.Extends.read ex (c.ready.directory.parent true),ref.more ex⟩
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp cells
    obtain ⟨r,mem⟩ : ∃r : Bool,y∈if r then c.b else c.a :=
      (List.mem_append.mp hy).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have payload : PayloadAt H y.addr y.point := by
      cases r
      · exact chain_payload c.ready.roots.leftSource.cells mem
      · exact chain_payload c.ready.roots.rightSource.cells mem
    obtain ⟨e,he,own,_⟩ := c.ready.members mem
    refine ⟨_,source_mem c mem,.inl ⟨.inl (payload.more ex),?_⟩⟩
    intro eq
    cases Option.some.inj (eq.symm.trans
      (Merger.Physical.SourceSplice.Extends.read ex ((c.ready.refs e he).2.1 r _ own)))
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp handles
  obtain ⟨⟨b,valid⟩,_,_,mark⟩ := c.ready.refs e he
  obtain ⟨r,y,owner,base⟩ := valid.owned
  obtain ⟨point,_,v,rd,xx,yy⟩ := valid.rows _ _ owner
  have tag : PayloadAt H e.addr y.point := by
    rw [base] at rd
    exact ⟨b,valid.primary,Option.map_eq_some_iff.mpr ⟨_,rd,xx⟩,Option.map_eq_some_iff.mpr ⟨_,rd,yy⟩⟩
  refine ⟨y.point,?_,.inl ⟨.inl (tag.more ex),?_⟩⟩
  · apply source_mem c (r:=r)
    rw [←c.ready.side]
    exact List.mem_filterMap.mpr ⟨e,he,owner⟩
  intro eq
  have no := Option.some.inj (eq.symm.trans (Merger.Physical.SourceSplice.Extends.read ex mark))
  unfold Merger.Physical.SharedHandle.Creation.markWord at no
  split_ifs at no

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
