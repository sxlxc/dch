module

public import DCH.Hull.ChartSlotGroveLower
import Mathlib.Tactic

/-! Counted join headers cannot be alias locations of either merger's private fields. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open Merger.Physical.SharedHandle.Alignment (addresses)
open JoinDelete.Physical

def PublicHeader (H : Rows 9) (i : ℕ) : Prop :=
  (∃x,Wire.word H i 2=some (.scalar x)) ∧
  (Wire.word H i 3=some .nil ∨ ∃j y,Wire.word H i 3=some (.ptr j) ∧ Wire.word H j 2=some (.scalar y))

theorem PublicHeader.disjoint {I : Merger.Inputs} {dir : ℕ} (c : Wire.SourcesAt H I dir)
    (header : PublicHeader H i) : i∉c.rows := by
  obtain ⟨⟨x,tag⟩,jump⟩ := header
  have collision {j} (f : Wire.word H i 2=some (.ptr j)) : False := by
    cases Option.some.inj (tag.symm.trans f)
  intro hi
  simp only [Wire.SourcesAt.rows,List.mem_append] at hi
  rcases hi with (head_|src)|hand
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at head_
    rcases head_ with eq|eq|eq <;> subst i
    · have addr : Wire.word H dir 3=some (.ptr c.l) := c.ready.directory.header false
      rcases jump with no|⟨j,y,to_,num⟩
      · cases Option.some.inj (addr.symm.trans no)
      have id := Word.ptr.inj (Option.some.inj (to_.symm.trans addr))
      have parent : Wire.word H c.l 2=some (.ptr dir) := c.ready.directory.parent false
      rw [id,parent] at num;cases Option.some.inj num
    · exact collision (c.ready.directory.parent false)
    · exact collision (c.ready.directory.parent true)
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp src
    obtain ⟨d,mem⟩ : ∃d : Bool,z∈if d then c.b else c.a :=
      (List.mem_append.mp hz).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨e,he,oc,_⟩ := c.ready.members mem
    exact collision ((c.ready.refs e he).2.1 d _ oc)
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hand
    have eq := Option.some.inj (tag.symm.trans (c.ready.refs _ he).2.2.2)
    unfold Merger.Physical.SharedHandle.Creation.markWord at eq
    split_ifs at eq

theorem headers (v : Layer hs ranks d p H)
    (hi : i∈[v.root,v.child,v.leaf]) : PublicHeader H i := by
  have count : Wire.word H v.child 2=some (.scalar v.pair.fork.lower.length) :=
    Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · refine ⟨⟨(v.pair.fork.upper.length : ℝ),Option.map_eq_some_iff.mpr ⟨_,v.pair.parent.data,rfl⟩⟩,
      .inr ⟨v.child,_,Option.map_eq_some_iff.mpr ⟨_,v.pair.parent.data,rfl⟩,count⟩⟩
  · exact ⟨⟨_,count⟩,.inr ⟨v.leftNode,_,Option.map_eq_some_iff.mpr ⟨_,v.pair.lowerLevel.data,rfl⟩,
      Merger.Physical.SourceSplice.Extends.read v.pair.extends_ v.lhs.current.count⟩⟩
  · exact ⟨⟨0,v.pair.extractor.count⟩,.inl (Option.map_eq_some_iff.mpr ⟨_,v.pair.extractor.header,rfl⟩)⟩

theorem header_private (v : Layer hs ranks d p H) :
    [v.root,v.child,v.leaf].Disjoint (v.pair.fork.lowerCache.rows++v.pair.fork.upperCache.rows) := by
  intro i hi in_
  exact (List.mem_append.mp in_).elim
    ((headers v hi).disjoint v.pair.currentImage.lowerCache)
    ((headers v hi).disjoint v.pair.currentImage.upperCache)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
