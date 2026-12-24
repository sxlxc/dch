module

public import DCH.Hull.ChartBucketRisePatchTrioFlowPublish
import Mathlib.Tactic

/-! Test the physical arity in the first return frame, using the equality flag from the search. Repeated keys never need an additional slot. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}

variable {u' v' : Device} {e₀ : Fin width_→Word}

open Perturb Filter IntervalTree.BTree
variable {ticket : Point→ℕ} {ids : List ℕ} {rs : List Sentinels.Symbolic.Report} {η : ℝ}
local notation "ExecutedRoot" => ChildEdit.Ancestor.Executed


local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open ChildEdit.Ancestor.InPlacePort (degreeSlot)
namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}

open Sentinels.Symbolic (endpoints)
open ChildEdit.Ancestor (Endpoint)
open ChildEdit.Ancestor.InPlacePort (Allows Current suffixBill suffixSize suffix_runs suffix_same bill)
variable {rep : Sentinels.Symbolic.Report}


namespace Probe
open ChildEdit.Ancestor (Fits)
variable {height : ℕ} {nodeX : Sentinels.Symbolic.Tree (height+1)}
variable {probe_ : Full}


def capacity : Script (PageKeyMachine.Width+47) 6 := ops [
  .read (ρ 28) 1 (ρ 40),.assignment (.arithmetic .add (ρ 26) (ρ 26) (ρ 41))]
def reset := Assignment.constant 0 (ρ 40)
def check : FullProg :=
  .seq (ρ 46) (capacity.code (ρ 46)) (.branch equal (reset.routine 6) (Routine.skip _ _))
def fits := Comparison.less (ρ 40) (ρ 41)

private theorem arity (entry : Arrived c (height+1) nodeX x i before_ found) :
    ∃a row,found.reg (ρ 28)=.ptr a ∧ found.heap.lookup a=some row ∧
      row 1=.scalar (((bottom c x height nodeX).2.arity:ℕ):ℝ) := by
  obtain ⟨tail,eq,_⟩ := deepest c x height nodeX []
  have stack := entry.stack
  rw [Seek.frames,eq] at stack
  generalize first : found.reg (ρ 28)=w at stack
  cases stack with
  | @cons a _ _ y tail rd zip rest =>
    obtain ⟨row,read,pair⟩ := LeafPage.Numeric.physical rd
    exact ⟨a,row,rfl,read,congrFun pair 1⟩

theorem Decided.modify {k : ℕ} {node : Sentinels.Symbolic.Tree (k+1)}
    (decided : Seek.Decided c fb k node x i before_ found)
    (heap : probe_.heap=found.heap)
    (same : ∀j,probe_.reg (ports j)=found.reg (ports j)) :
    Seek.Decided c fb k node x i before_ probe_ := by
  obtain ⟨u,reach,eq,low,head,zero⟩ := decided.trace
  exact ⟨(same (Seek.pin 2)).trans decided.sign,u,reach,heap.trans eq,
    fun j ne => (same _).trans (low j ne),(same _).trans head,(same _).trans zero⟩

private theorem fits_iff (root_ : epoch.tree.root=.live (height+1) nodeX) :
    Fits c epoch x ↔ order c x (height+1) nodeX=.eq ∨
      (bottom c x height nodeX).2.arity<2*degree c.exponent := by
  refine ⟨fun fit => fit _ _ root_,?_⟩
  intro ok n t ptr
  have same := ptr.symm.trans root_
  obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj same).1
  obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj same).2
  exact ok

theorem outside (j : Fin (Seek.width+4)) (l : Fin 47) (hi : 36≤l.val) :
    ports j≠ρ l := by
  intro eq
  have same := congrArg Fin.val eq
  change j.val=PageKeyMachine.Width+l.val at same
  have lt : j.val<PageKeyMachine.Width+32+4 := j.isLt
  omega


theorem check_runs (decision : Seek.Decided c fb height nodeX x i before_ found)
    (root_ : epoch.tree.root=.live (height+1) nodeX)
    (degree_ : before_.reg (ρ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent)
    (hit : equal.target found=some (decide (order c x (height+1) nodeX=.eq))) :
    ∃u,check.Runs found u 7 found.size ∧ u.size=found.size ∧
      Seek.Decided c fb height nodeX x i before_ u ∧ fits.target u=some (decide (Fits c epoch x)) := by
  let entry := arrive decision
  let ar := (bottom c x height nodeX).2.arity
  let g := degree c.exponent
  obtain ⟨a,cell,first,read,count⟩ := arity entry
  let u := (found.put (ρ 40) (.scalar (ar:ℝ))).put (ρ 41) (.scalar ((g:ℝ)+g))
  have ev : capacity.exec found=some u := by
    simp [capacity,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,u,Store.put,
      first,read,count,ar,g,entry.degree,degree_]
  have keep (j) : u.reg (ports j)=found.reg (ports j) := by
    simp [u,Store.put,outside j 40 (by decide),outside j 41 (by decide)]
  have branch_ : equal.target u=some (decide (order c x (height+1) nodeX=.eq)) := by
    simpa [equal,Comparison.target,u,Store.put] using hit
  have one := (capacity.sound (ρ 46) ev).1
  have twice : u.reg (ρ 41)=.scalar (↑(2*g:ℕ)) := by simp [u,Store.put,two_mul]
  by_cases seen : order c x (height+1) nodeX=.eq
  · rw [decide_eq_true seen] at branch_
    let v := u.put (ρ 40) (.scalar 0)
    have next : (reset.routine 6).Runs u v 1 u.size := Assignment.runs rfl
    have two := Routine.branch_runs (P:=reset.routine 6) (Q:=Routine.skip _ _) branch_ next
    refine ⟨v,(Routine.seq_runs (ρ 46) one two).mono (by decide) (by simp [u];exact le_rfl),
      rfl,Decided.modify decision rfl ?_,?_⟩
    · intro j; simp [v,Store.put,outside j 40 (by decide),keep]
    have pos : 0<2*g := Nat.mul_pos (by decide) positive
    simp [fits,Comparison.target,v,Store.put,twice,fits_iff root_,seen]
    exact positive
  · rw [decide_eq_false_iff_not.mpr seen] at branch_
    have two := Routine.branch_runs (P:=reset.routine 6) (Q:=Routine.skip _ _) branch_ (Routine.skip_runs u)
    refine ⟨u,(Routine.seq_runs (ρ 46) one two).mono (by decide) (by simp [u];exact le_rfl),
      rfl,Decided.modify decision rfl keep,?_⟩
    have count_ : u.reg (ρ 40)=.scalar (ar:ℝ) := by simp [u,Store.put]
    simp only [fits,Comparison.target,twice,count_,fits_iff root_,seen,false_or,ar,g]
    norm_cast

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
