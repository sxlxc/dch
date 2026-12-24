module

public import DCH.Hull.ChartBucketRisePatchRepeat
import Mathlib.Tactic

/-! Physical publication slots of an internal page. Its child-facing numeric descriptor publishes the permanent terminal route of this page, while the page’s first field routes into the directory of its own children. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}

variable {s t : Mem} {left_ : Bool} {ptr tail : Word} {C : Finset ℕ}
  {old : Item α} {fs : List (Page.Frame α)} {Q : Mem → Prop}
open PairPage (identical)
open HierarchySeekMachine (flagWord)


open HierarchySeekMachine (Held)

structure Shell where
  page : ℕ
  descriptor : ℕ
  header : ℕ
  side : ℕ
  low : ℕ
  high : ℕ
  mark : ℕ
  arity : ℕ
  distinct : page≠descriptor ∧ page≠low ∧ page≠high ∧ descriptor≠low ∧ descriptor≠high ∧ low≠high
  fixed : Disjoint ({header,side,mark} : Finset ℕ) {page,descriptor,low,high}

def Shell.mutable (f : Shell) : Finset ℕ := {f.page,f.descriptor,f.low,f.high}
def Shell.anchors (f : Shell) : Finset ℕ := {f.header,f.side,f.mark}
def Shell.region (f : Shell) := f.mutable ∪ f.anchors

def Shell.row (f : Shell) (root : ℕ) := ρ (.ptr root) (.ptr f.header) (.ptr f.header) (.ptr f.descriptor)
def Shell.hdr (f : Shell) (node : ℕ) := ρ (.ptr node) (.scalar (f.arity:ℝ)) (.ptr f.low) (.ptr f.high)
def endpointRow (ptr : ℕ) (tail : Word) := ρ (.scalar 0) (.ptr ptr) (.ptr ptr) tail

structure Face (h : Rows 4) (f : Shell) (p : Ports) : Prop where
  page : ∃root,h.lookup f.page=some (f.row root)
  desc : ∃u v,h.lookup f.descriptor=some (descRow u v f.mark)
  header : Held h f.header 3 (.ptr f.side)
  side : h.lookup f.side=some (f.hdr p.node)
  low : h.lookup f.low=some (endpointRow p.low (.ptr f.side))
  high : h.lookup f.high=some (endpointRow p.high .nil)
  mark : h.lookup f.mark=some (ρ .nil .nil (.ptr f.page) .nil)

variable {f : Shell}
theorem Face.move (old : Face h f p) (same : ∀i∈f.region,k.lookup i=h.lookup i) :
    Face k f p := by
  obtain ⟨⟨_,page⟩,⟨_,_,desc⟩,⟨_,header,next⟩,side,low,high,mark⟩ := old
  refine ⟨⟨_,(same _ ?_).trans page⟩,⟨_,_,(same _ ?_).trans desc⟩,⟨_,(same _ ?_).trans header,next⟩,
    (same _ ?_).trans side,(same _ ?_).trans low,(same _ ?_).trans high,(same _ ?_).trans mark⟩ <;>
    simp [Shell.region,Shell.mutable,Shell.anchors]

theorem Face.live (old : Face h f p) : f.region ⊆ h.keys := by
  obtain ⟨⟨_,page⟩,⟨_,_,desc⟩,⟨_,header,_⟩,side,low,high,mark⟩ := old
  simp only [Shell.region,Shell.mutable,Shell.anchors,Finset.union_subset_iff,
    Finset.insert_subset_iff,Finset.singleton_subset_iff]
  exact ⟨⟨Finmap.mem_of_lookup_eq_some page,Finmap.mem_of_lookup_eq_some desc,
    Finmap.mem_of_lookup_eq_some low,Finmap.mem_of_lookup_eq_some high⟩,
    Finmap.mem_of_lookup_eq_some header,Finmap.mem_of_lookup_eq_some side,Finmap.mem_of_lookup_eq_some mark⟩

def position : Code := ops [.read 29 1 24,.read 24 3 24,.read 24 0 27,.read 24 2 30,.read 24 3 31,
  .read 30 1 19,.read 31 1 20]

theorem position_exec (s : Mem) (face : Face s.heap f p)
    (at_ : s.reg 29=.ptr f.page) (child_ : s.reg 28=.ptr a) (zip : s.reg 21=ptr) :
    ∃t,position.exec s=some t ∧ t.heap=s.heap ∧ Entry t p.node p.low p.high a ptr ∧
      t.reg 29=.ptr f.page ∧ t.reg 30=.ptr f.low ∧ t.reg 31=.ptr f.high := by
  obtain ⟨root,rd⟩ := face.page
  obtain ⟨hdr,hd,nxt⟩ := face.header
  let t := ((((((s.put 24 (.ptr f.header)).put 24 (.ptr f.side)).put 27 (.ptr p.node)).put 30
    (.ptr f.low)).put 31 (.ptr f.high)).put 19 (.ptr p.low)).put 20 (.ptr p.high)
  refine ⟨t,?_,rfl,⟨zip,rfl,rfl,rfl,child_⟩,at_,rfl,rfl⟩
  simp [position,ops,Script.exec,Atom.exec,Store.put,at_,rd,hd,nxt,face.side,face.low,face.high,
    Shell.row,Shell.hdr,endpointRow,BTree.Addressed.DirectoryMachine.row,t]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
