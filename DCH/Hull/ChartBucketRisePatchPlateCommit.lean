module

public import DCH.Hull.ChartBucketRisePatchPlateRenew
import Mathlib.Tactic

/-! Track ownership of the exact active historical page through the descriptor commit. The spine contains all mutable records and the original header addresses the new sidecar. -/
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


open PageSeekMachine (kept_keys)
open NavigationBuildMachine (wrapRow emit states emit_runs)
open PairPage (identical)
variable {base : Rows 4} {A B : Finset ℕ} {p : Ports}
    {src dst : Item α→Ports→ℕ→Prop} {st : Sentinels.Symbolic.RecordKeys.Store α}
    {side lo hi : ℕ}

open NavigationBuildMachine (Bounds)
open PageCollectMachine (items)
open BTree.Addressed.DirectoryMachine (Stored)
open NavigationTraversal (Canonical)
open QueryPageMachine (directory)
variable {root : ℕ}

variable {xs : List ℕ}

open NavigationRenewal (Source sourceRows)
open NavigationRetirement (Owned Foreign)
open HierarchySeekMachine (Held)
variable {image : Incremental.ResidentBase.Image} {reg : ℕ} {beforeHeap afterHeap : Rows 6}

open NavigationCommit (core ParentTip)
open NavigationSpliceRepack (localKept hide)

structure Encased (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (base : Rows 4)
    (heap : Rows 6) (header : ℕ) (st : Sentinels.Symbolic.RecordKeys.Store α) : Prop where
  at_ : ∃side lo hi p A ns,
    Plate addr (Pin addr slot fb tag base) (Arena.project heap) st p A side lo hi ∧
    Held (Arena.project heap) header 3 (.ptr side) ∧
    Owned heap header ns ∧ sideArea A side lo hi ⊆ ns.toFinset

theorem plate_commit (s : NavigationCommit.Mem)
    (sec : SecondaryHeader.At s.heap reg a image n) (owned : Owned s.heap a xs)
    (private_ : Foreign xs reg a image) (resident : s.reg 45=.ptr reg) (ptr : s.reg 0=.ptr w)
    (arity : s.reg 40=.scalar (st.arity:ℝ)) (tip : ParentTip s.heap reg d a xs image)
    (page : Ref addr (core s.heap reg d a xs) st.dir w)
    (canon : Canonical st.dir)
    (bounds : ∀e∈PageCollectMachine.items st.dir,Bounds addr slot fb tag base e)
    (keep : Kept base (core s.heap reg d a xs))
    {after time peak} (call : NavigationCommit.program.Runs s after time peak) :
    Encased addr slot fb tag base after.heap a st := by
  obtain ⟨t,r,edit,_,_,dest,count,source,sec',own',_,_,fixed,_⟩ :=
    NavigationCommit.repoint_runs addr slot id s reg st xs sec owned private_ resident ptr tip page canon
      (fun e he => (bounds e he).mono keep)
  obtain ⟨u,ns,side,lo,hi,done,_,_,hs,_,_,_,published,owner,_,_,_,fresh,_⟩ :=
    NavigationRenewal.renew_runs addr slot id id t reg st xs sec' own' private_
      (dest.trans resident) (count.trans arity) source
  have kept : Kept base (sourceRows t.heap a xs) := by
    simp only [id] at fixed
    rw [←fixed] at keep
    exact fun i row rd => localKept _ [reg,d] i row (keep _ _ rd)
  obtain ⟨side',lo',hi',_,_,hp,p,A,plate,live⟩ := plate_renew t sec' own' private_
    (dest.trans resident) (count.trans arity) source bounds kept done
  have actual := Routine.seq_runs 0 edit done
  rw [PairPage.identical call actual]
  have same : side=side' := by
    exact Word.ptr.inj (hs.symm.trans hp)
  subst side'
  exact ⟨side,lo',hi',p,A,ns,plate,published,owner,live.trans fresh.symm.subset⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
