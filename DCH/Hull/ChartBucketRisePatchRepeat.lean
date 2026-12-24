module

public import DCH.Hull.ChartBucketRisePatchPost
import Mathlib.Tactic

/-! The singleton repair is repeatable. The same execution that meets the clock and preserves the caller’s fields also re-establishes the exact local layout and the bindings into the child region. -/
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


variable {marks : List Mark} {leaf : ℕ} {R₀ : Finset ℕ}
local notation "prevs" => NavigationRepairFocus.prior
local notation "nexts" => NavigationRepairFocus.following


theorem Foot.after (s : Wide)
    (lay : Foot addr src (lower s).heap (Page.close fs (.tip old)).ret p A)
    (separate : Disjoint R₀ A) (off : Disjoint base.keys (R₀∪A))
    (other : ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Pin addr slot fb tag base z v arg)
    (source : Kept base (lower s).heap) (fresh : Bounds addr slot fb tag base e)
    (same : addr old.data=addr e.data)
    (entry : Entry (lower s) p.node p.low p.high (addr e.data) ptr)
    (loaded : Prepared addr slot fb tag (lower s) fs e p.node leaf R₀ C)
    {after time peak} (done : edit.Runs s after time peak) :
    Renewed addr slot fb tag base (Page.close fs (.tip e)).ret p.node A (lower after) := by
  obtain ⟨u,go,_⟩ := edit4_runs (lower s) loaded
  let v := RecordFields.store (Arena.metadata (F:=4) s.heap) u
  have call := edit_stable.runs (Arena.metadata (F:=4) s.heap) go
  have start : RecordFields.store (Arena.metadata (F:=4) s.heap) (lower s)=s :=
    congrArg (PointerMachine.Store.mk s.reg) (Arena.heap_project _)
  have back : lower v=u := congrArg (PointerMachine.Store.mk u.reg) (Arena.project_heap _ _)
  rw [start] at call
  obtain ⟨cursor,lo,hi,marks,raw,_,plan,initial⟩ := loaded.stage
  have low := Word.ptr.inj (initial.low.symm.trans entry.low)
  have high := Word.ptr.inj (initial.high.symm.trans entry.high)
  subst lo hi
  rw [identical done call,back]
  exact lay.post (lower s) plan raw separate off other source fresh same initial go

theorem Foot.again_runs (s : Wide) (st : Sentinels.Symbolic.RecordKeys.Store α) (g : ℕ)
    (query : Key) (canonical : NavigationTraversal.Canonical st.dir)
    (lay : Foot addr src h st.dir p A) (same : ∀i∈A,(lower s).heap.lookup i=h.lookup i)
    (unchanged : addr (st.dir.seek query []).ret.1.entry.data=addr e.data)
    (base_ : Kept base (lower s).heap) (off : Disjoint base.keys (R₀∪A))
    (other : let fs := (st.dir.seek query []).ret.1.path
      ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Pin addr slot fb tag base z v arg)
    (fresh : Bounds addr slot fb tag base e)
    (raw : Raw (lower s).heap ptr (st.dir.seek query []).ret.1.path R₀) (separate : Disjoint R₀ A)
    (entry : Entry (lower s) p.node p.low p.high (addr e.data) ptr) :
    let f := (st.dir.seek query []).ret.1
    let answer := st.repair g f (.one e)
    ∃t dir leaf C,edit.Runs s t (40*answer.time) s.size ∧
      answer.ret=.one ⟨st.arity,dir⟩ ∧ Insert.insert leaf C⊆A ∧
      Mutation s.heap t.heap (changed leaf R₀ C) ∧
      Updated addr slot fb tag (lower s) (lower t) dir p.node (changed leaf R₀ C) ∧
      Kept base (lower t).heap ∧ Renewed addr slot fb tag base dir p.node A (lower t) := by
  let f := (st.dir.seek query []).ret.1
  have backed : (Page.close f.path (.tip f.entry)).ret=st.dir :=
    NavigationRepairFocus.reconstruct query canonical []
  have local_ : Foot addr src h (Page.close f.path (.tip f.entry)).ret p A := backed ▸ lay
  have initial : Foot addr src (lower s).heap (Page.close f.path (.tip f.entry)).ret p A :=
    local_.move same (fun _ _ _ _ hit => hit)
  obtain ⟨leaf,C,sub,loaded⟩ := local_.prepare (lower s) same unchanged base_ off
    (fun z hz v arg mem => (other z hz v arg mem).supply) fresh raw separate entry
  obtain ⟨t,go,memory,out⟩ := edit_runs s loaded
  have bound : changed leaf R₀ C⊆R₀∪A := by
    unfold changed
    rw [Finset.singleton_union]
    exact Finset.union_subset_union_right sub
  have kept := out.1.preserve base_ (off.mono_right bound)
  have next := initial.after s separate off other base_ fresh unchanged entry loaded go
  refine ⟨t,_,leaf,C,go.mono ?_ le_rfl,rfl,sub,memory,out,kept,next⟩
  simp only [Sentinels.Symbolic.RecordKeys.Store.repair,clock,f]
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
