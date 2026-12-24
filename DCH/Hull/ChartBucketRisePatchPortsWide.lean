module

public import DCH.Hull.ChartBucketRisePatchMounted
import Mathlib.Tactic

/-! Lift publication and setup to the physical six-field record machine and expose their separate clocks. The ownership links in fields four and five are untouched. -/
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
variable {f : Shell}


def arrange := RecordFields.routine (position.code 0) 2
def commit := RecordFields.routine (publish.code 0) 2
def repair : Routine 32 6 := .seq 0 arrange (.seq 0 edit commit)

theorem arrange_runs (s : Wide) (face : Face (lower s).heap f p)
    (at_ : s.reg 29=.ptr f.page) (child_ : s.reg 28=.ptr a) (zip : s.reg 21=ptr) :
    ∃t,arrange.Runs s t 14 s.size ∧ t.heap=s.heap ∧ Entry (lower t) p.node p.low p.high a ptr ∧
      t.reg 29=.ptr f.page ∧ t.reg 30=.ptr f.low ∧ t.reg 31=.ptr f.high := by
  obtain ⟨u,ev,same,out,pg,lo,hi⟩ := position_exec (lower s) face at_ child_ zip
  let v := RecordFields.store (Arena.metadata (F:=4) s.heap) u
  have call := (RecordFields.script_stable position 0).runs (Arena.metadata (F:=4) s.heap)
    (position.sound 0 ev).1
  have start : RecordFields.store (Arena.metadata (F:=4) s.heap) (lower s)=s :=
    congrArg (PointerMachine.Store.mk s.reg) (Arena.heap_project _)
  have back : lower v=u := congrArg (PointerMachine.Store.mk u.reg) (Arena.project_heap _ _)
  have size : (lower s).size=s.size := congrArg Finset.card (Arena.project_keys _)
  rw [start,size] at call
  refine ⟨v,call.mono (by decide) le_rfl,?_,by rw [back];exact out,pg,lo,hi⟩
  exact (congrArg (RecordFields.heap (Arena.metadata (F:=4) s.heap)) same).trans (Arena.heap_project _)

theorem commit_runs (s : Wide) (face : Face (lower s).heap f L)
    (bind : Binding addr slot fb tag (lower s).heap l p) (root : p.node=L.node)
    (at_ : s.reg 29=.ptr f.page) (first : s.reg 30=.ptr f.low) (last : s.reg 31=.ptr f.high)
    (input : Input (lower s) p.low p.high .nil) :
    ∃t,commit.Runs s t 28 s.size ∧ Mutation s.heap t.heap f.mutable ∧
      Effect (lower s).heap (lower t).heap f.mutable ∧ Mounted (lower t).heap f p ∧
      t.reg 29=.ptr f.page ∧ t.reg 30=.ptr f.low ∧ t.reg 31=.ptr f.high ∧ t.reg 25=.ptr f.descriptor := by
  obtain ⟨u,ev,same,pg,lo,hi,desc⟩ := publish_exec (lower s) face bind root at_ first last input
  let v := RecordFields.store (Arena.metadata (F:=4) s.heap) u
  have call := (RecordFields.script_stable publish 0).runs (Arena.metadata (F:=4) s.heap)
    (publish.sound 0 ev).1
  have start : RecordFields.store (Arena.metadata (F:=4) s.heap) (lower s)=s :=
    congrArg (PointerMachine.Store.mk s.reg) (Arena.heap_project _)
  have back : lower v=u := congrArg (PointerMachine.Store.mk u.reg) (Arena.project_heap _ _)
  have size : (lower s).size=s.size := congrArg Finset.card (Arena.project_keys _)
  rw [start,size] at call
  obtain ⟨eff,mounted⟩ := face.publish root
  rw [←same] at eff mounted
  refine ⟨v,call.mono (by decide) le_rfl,lift eff,?_,?_,pg,lo,hi,desc⟩ <;> rw [back] <;> assumption

theorem Mutation.next {h k m : Rows 6} (x_ : Mutation h k A) (y_ : Mutation k m B) :
    Mutation h m (A ∪ B) := by
  refine ⟨y_.shape.trans x_.shape,y_.metadata.trans x_.metadata,?_⟩
  intro i hi
  simp only [Finset.mem_union,not_or] at hi
  exact (y_.outside i hi.2).trans (x_.outside i hi.1)

theorem Mutation.enlarge {h k : Rows 6} (x_ : Mutation h k A) (sub : A⊆B) :
    Mutation h k B :=
  ⟨x_.shape,x_.metadata,fun i hi => x_.outside i (fun hit => hi (sub hit))⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
