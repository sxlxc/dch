module

public import DCH.Hull.ChartBucketRisePatchPortsWide
import Mathlib.Tactic

/-! A full singleton return including activation and publication of the parent page. All operations use the same six-field heap. The answer preserves the parent’s allocation and slot addresses. -/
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

variable {R₀ : Finset ℕ}
local notation "prevs" => NavigationRepairFocus.prior
local notation "nexts" => NavigationRepairFocus.following


structure Active (addr slot : α → ℕ) (fb : Row) (tag : Point→ℕ) (base h : Rows 4)
    (l : Page α) (p : Ports) (f : Shell) (A : Finset ℕ) : Prop where
  kept : Kept base h
  page : Mounted h f p
  local_ : Foot addr (Pin addr slot fb tag base) h l p A
  apart : Disjoint f.region A
  external : Disjoint base.keys (f.region∪A)

theorem Active.view (ok : Active addr slot fb tag base h l p f A) :
    Binding addr slot fb tag h l p := ok.local_.binding ok.kept

theorem Active.side (ok : Active addr slot fb tag base h l p f A) :
    NavigationSidecar.At addr slot fb tag h ⟨f.arity,l⟩ f.side f.low f.high :=
  ok.page.toFace.sidecar ok.view

theorem Active.bounds (ok : Active addr slot fb tag base h l p f A)
    {slots : ℕ→ℕ} (at_ : slots f.page=f.low) :
    Bounds id slots fb tag h (PageResidentMachine.item f.page l) :=
  ok.page.bounds ok.view at_

theorem Active.move (ok : Active addr slot fb tag base h l p f A)
    (same : ∀i∈f.region∪A,k.lookup i=h.lookup i) (pass : Kept base k) :
    Active addr slot fb tag base k l p f A := by
  have fixed (i) (hi : i∈f.region) := same i (Finset.mem_union_left _ hi)
  have pg := ok.page.toFace.move fixed
  exact ⟨pass,⟨pg,(fixed _ (by simp [Shell.region,Shell.mutable])).trans ok.page.read,
    (fixed _ (by simp [Shell.region,Shell.mutable])).trans ok.page.descriptor⟩,
    ok.local_.move (fun i hi => same i (Finset.mem_union_right _ hi)) (fun _ _ _ _ hit => hit),
    ok.apart,ok.external⟩

theorem return_runs (s : Wide) (st : Sentinels.Symbolic.RecordKeys.Store α) (g : ℕ)
    (query : Key) (canonical : NavigationTraversal.Canonical st.dir) (arity : f.arity=st.arity)
    (lay : Foot addr src h st.dir p A) (same : ∀i∈A,(lower s).heap.lookup i=h.lookup i)
    (unchanged : addr (st.dir.seek query []).ret.1.entry.data=addr e.data)
    (base_ : Kept base (lower s).heap) (off : Disjoint base.keys (R₀∪A))
    (other : let fs := (st.dir.seek query []).ret.1.path
      ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Pin addr slot fb tag base z v arg)
    (fresh : Bounds addr slot fb tag base e)
    (raw : Raw (lower s).heap ptr (st.dir.seek query []).ret.1.path R₀) (separate : Disjoint R₀ A)
    (face : Face (lower s).heap f p) (clear : Disjoint f.region (R₀∪A)) (outside_ : Disjoint base.keys f.region)
    (at_ : s.reg 29=.ptr f.page) (child_ : s.reg 28=.ptr (addr e.data)) (zip : s.reg 21=ptr) :
    let focus_ := (st.dir.seek query []).ret.1
    let answer := st.repair g focus_ (.one e)
    ∃t dir new_,repair.Runs s t (40*answer.time+44) s.size ∧
      answer.ret=.one ⟨f.arity,dir⟩ ∧ Mutation s.heap t.heap ((R₀∪A)∪f.mutable) ∧
      Active addr slot fb tag base (lower t).heap dir new_ f A ∧ new_.node=p.node ∧
      t.reg 29=.ptr f.page ∧ t.reg 30=.ptr f.low ∧ t.reg 31=.ptr f.high ∧ t.reg 25=.ptr f.descriptor := by
  obtain ⟨u,start,heap,entry,page,lo,hi⟩ := arrange_runs s face at_ child_ zip
  have same_ : (lower u).heap=(lower s).heap := congrArg Arena.project heap
  obtain ⟨v,dir,leaf,C,work,eq,sub,change_,out,pass,⟨new_,root,done,args⟩⟩ :=
    lay.again_runs u st g query canonical (by rw [same_];exact same) unchanged
      (by rw [same_];exact base_) off other fresh (by rw [same_];exact raw) separate entry
  have bound : changed leaf R₀ C⊆R₀∪A := by
    unfold changed
    rw [Finset.singleton_union]
    exact Finset.union_subset_union_right sub
  have keep := out.2.2
  have old : Face (lower v).heap f p := by
    apply face.move
    intro i hit
    rw [out.1.frame _ (fun mem => Finset.disjoint_left.mp clear hit (bound mem)),same_]
  obtain ⟨t,finish_,memory,eff,final,pg,ll,hh,dd⟩ := commit_runs v old (done.binding pass) root
    ((keep 29 (by decide)).trans page) ((keep 30 (by decide)).trans lo) ((keep 31 (by decide)).trans hi) args
  have call := Routine.seq_runs 0 start (Routine.seq_runs 0 work finish_)
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have size' : v.size=u.size := congrArg Finset.card change_.shape
  have fr := (Finset.disjoint_union_right.mp clear).2
  have sub_ : f.mutable ⊆ f.region := Finset.subset_union_left
  have kept := eff.preserve pass (outside_.mono_right sub_)
  rw [heap] at change_
  refine ⟨t,dir,new_,call.mono ?_ ?_,by rw [arity];exact eq,(change_.enlarge bound).next memory,
    ⟨kept,final,done.stay eff (fr.mono_left sub_).symm,fr,
      Finset.disjoint_union_right.mpr ⟨outside_,(Finset.disjoint_union_right.mp off).2⟩⟩,root,pg,ll,hh,dd⟩
  · omega
  · omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
