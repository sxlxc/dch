module

public import DCH.Hull.ChartSlotGrovePortalClear
import Mathlib.Tactic

/-! Recover an untouched subtree by induction over its original Join calls. Every link follows its own point and each counted header is protected by a point at its head. -/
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

theorem tip_clear (live : At d H S node X)
    (bottom : ∀x∈X,FingerTree.Code.read H x.addr 5=some .nil)
    (clean : Clear H K S) : Reachable d K node X := by
  intro x hx
  obtain ⟨n,path⟩ := live.vertical x hx
  rw [←live.hull.handles _ hx]
  have slot_ := clean.cell live.hull hx
  have hdr := clean.header live.hull live.thread live.count hx
  cases path with
  | leaf here top last =>
    have owner (y) (hy : y∈X) : Wire.word H y.addr 2=some (.ptr node) := by
      obtain ⟨_,yp⟩ := live.vertical y hy
      exact yp.origin.1.level
    exact ⟨0,.leaf (clean.here live.hull hx here) (clean.top live.hull live.thread live.count owner hx)
      ⟨(slot_ 5 (by decide)).trans last.end_,(slot_ 1 (by decide)).trans last.next,
       (slot_ 8 (by decide)).trans last.prev,(hdr 1 (by decide)).trans last.first,
       (hdr 8 (by decide)).trans last.last,(hdr 2 (by decide)).trans last.one,
       (hdr 0 (by decide)).trans last.empty⟩⟩
  | push _ _ step _ _ => cases Option.some.inj ((bottom x hx).symm.trans step)

theorem fork_clear (m : Mounted H J d S T A B i j child leaf root)
    (clean : Clear J K (S∪T)) (left : Reachable d K i A) (right : Reachable d K j B) :
    Reachable d K root m.fork.upper := by
  have low (x) (hx : x∈m.fork.lower) := (m.low x hx).2
  have high (x) (hx : x∈m.fork.upper) := (m.high x hx).2
  have mid : Wire.word J child 2=some (.scalar m.fork.lower.length) :=
    Option.map_eq_some_iff.mpr ⟨_,m.lowerLevel.data,rfl⟩
  have top : Wire.word J root 2=some (.scalar m.fork.upper.length) :=
    Option.map_eq_some_iff.mpr ⟨_,m.parent.data,rfl⟩
  have bot : Reachable d K child m.fork.lower := by
    intro x hx
    obtain ⟨r,_,z,hz,pt,edge⟩ := (m.low _ hx).1
    have below : ∃n,Vertical K (d.base z.point) (if r then j else i) z.addr n := by
      cases r
      · exact left _ hz
      · exact right _ hz
    obtain ⟨n,path⟩ := below
    rw [pt] at path
    have hull := m.currentImage.lowerHull
    have here := clean.here hull hx (Wire.current m.lowerLevel.level.cells low hx)
    rw [hull.handles _ hx] at here
    refine ⟨n+1,.push here (clean.top hull m.lowerLevel.level mid low hx)
      ((clean.cell hull hx 5 (by decide)).trans edge)
      (clean.portal hull hx m.lowerLevel.level mid (m.location_low hx) r ?_) path⟩
    cases r <;> exact Option.map_eq_some_iff.mpr ⟨_,m.lowerLevel.data,rfl⟩
  intro x hx
  obtain ⟨r,_,z,hz,pt,edge⟩ := (m.high _ hx).1
  have mem : z∈m.fork.lower := by cases r;exact hz;cases hz
  obtain ⟨n,path⟩ := bot _ mem
  rw [pt] at path
  have hull := m.currentImage.upperHull
  have here := clean.here hull hx (Wire.current m.parent.level.cells high hx)
  rw [hull.handles _ hx] at here
  exact ⟨n+1,.push here (clean.top hull m.parent.level top high hx)
    ((clean.cell hull hx 5 (by decide)).trans edge)
    (clean.portal hull hx m.parent.level top (m.location_high hx) false
      (Option.map_eq_some_iff.mpr ⟨_,m.parent.data,rfl⟩)) path⟩

theorem family_clear (tree : Family hs ranks pool d H l node X)
    (clean : Clear H K l.lines) : Reachable d K node X := by
  induction tree with
  | tip live leaf _ => exact tip_clear live leaf.bottom clean
  | branch points _ _ m _ _ dis _ _ left right =>
    rw [points] at clean
    exact fork_clear m clean (left (clean.restrict m.extends_ Finset.subset_union_left))
      (right (clean.restrict m.extends_ Finset.subset_union_right))

theorem sibling_clear (clear : Clear v.prior K v.other.lines) : Sibling v D K := by
  intro L later
  have c := clear.later (Extends.refl _) later
  unfold Layer.other at c
  cases h : v.side <;> simp only [h,pair,Bool.false_eq_true,ite_false,ite_true,
    Bool.not_false,Bool.not_true] at c ⊢
  · exact family_clear v.rhs c
  · exact family_clear v.lhs c

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
