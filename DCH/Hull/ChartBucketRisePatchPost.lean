module

public import DCH.Hull.ChartBucketRisePatchResume
import Mathlib.Tactic

/-! Preserve the exact parent footprint and rebind the changed tip to the new child during the existing singleton execution. -/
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


def Renewed (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (base : Rows 4)
    (l : Page α) (n : ℕ) (A : Finset ℕ) (s : Mem) :=
  ∃p : Ports,p.node=n ∧ Foot addr (Pin addr slot fb tag base) s.heap l p A ∧ Input s p.low p.high .nil

theorem finish (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (base h : Rows 4)
    (l : Page α) (n : ℕ) (A : Finset ℕ) :
    Resume addr slot fb tag base h l n A .nil (Renewed addr slot fb tag base l n A) := by
  intro s p eq _ lay input marked
  have stop : test.target s=some false := by simp [test,Comparison.target,marked,input.nil_,flagWord]
  exact ⟨_,_,_,(Routine.while_done (reg:=0) (body:=body) stop),p,eq,lay,input⟩

theorem Foot.post (s : Mem)
    (lay : Foot addr src s.heap (Page.close fs (.tip old)).ret p A)
    (plan : Plan addr slot fb tag (mask (mask s.heap R₀) {leaf}) p.node p.low p.high fs.reverse marks leaf C)
    (raw : Raw s.heap ptr fs R₀) (separate : Disjoint R₀ A)
    (outside_ : Disjoint base.keys (R₀∪A))
    (other : ∀z∈prevs fs++nexts fs,∀v arg,src z v arg → Pin addr slot fb tag base z v arg)
    (source : Kept base s.heap) (fresh : Bounds addr slot fb tag base e)
    (same : addr old.data=addr e.data)
    (input : Entry s p.node p.low p.high (addr e.data) ptr)
    {after time peak} (done_ : edit4.Runs s after time peak) :
    Renewed addr slot fb tag base (Page.close fs (.tip e)).ret p.node A after := by
  obtain ⟨u,w,go,done,rev,edit,high⟩ := Reverse.run_runs s raw input.stack
  have large : Plan addr slot fb tag (mask u.heap R₀) p.node p.low p.high fs.reverse marks leaf C := by
    rw [edit.same];exact plan.mono trim
  have state : Walk.State u w .nil p.node p.low p.high :=
    ⟨done.prev,done.nil_,done.top,(high 27 (by decide)).trans input.node,
      (high 19 (by decide)).trans input.low,(high 20 (by decide)).trans input.high⟩
  obtain ⟨t,next_,⟨out,l,r,last,back⟩,effect,pass⟩ := Walk.run_runs u rev large state
  have change := edit.together effect

  have active := lay.stay change separate.symm
  have actual : Plan addr slot fb tag t.heap p.node p.low p.high fs.reverse marks leaf C :=
    plan.mono (fun _ _ rd => change.kept _ _ (trim _ _ rd))
  obtain ⟨far,near⟩ := Finset.disjoint_union_right.mp outside_
  have target : t.reg 28=.ptr (addr e.data) :=
    (pass 28 (by decide)).trans ((high 28 (by decide)).trans input.page_)
  obtain ⟨z,_,_,final,renewed⟩ := active.resume actual back separate near other (change.preserve source far)
    fresh same target last.node last.prev last.nil_ (finish addr slot fb tag base t.heap _ p.node A)
  rw [identical done_ (Routine.seq_runs 0 (Routine.seq_runs 0 go next_) final)]
  exact renewed

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
