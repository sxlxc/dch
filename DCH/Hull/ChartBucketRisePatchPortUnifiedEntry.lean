module

public import DCH.Hull.ChartBucketRisePatchPortFirstPublish
public import DCH.Hull.ChartBucketRenewCommand
import Mathlib.Tactic

/-! A single physical test decides whether the command needs its initial root. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys hiding Report
open Growth.Epoch (slot slot_ne)
open Growth.Epoch.Journal (Driver State one)
open Merger.Physical.BridgeCode (Script Atom ops)
open Batch (atExtra Extras)
open scoped Classical

variable {K : ℕ} {c : Config} {idx : Epoch} {q own frame after : Rows 6} {fb : Row} {m b : Fleet}
    {ids : List ℕ} {ticket : Point→ℕ} {N M k : ℕ} {rs : List Report}
    {tree : Sentinels.Symbolic.Tree (k+1)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j : ℕ}



open Kinetic (degree)
open Seek.Up.Flat (Local Retained)
open Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort
  (degreeSlot Allows bill amount capacity)
open Sentinels.Symbolic (endpoints)
variable {post : Config} {e : Extras} {time : ℕ} {s t : Work K}
local notation "IP" => Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published

namespace Unified
open Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort (firstPublish firstPublish_runs)
variable {h : Rows 6} {w : Word} {r : Report}


inductive Available (c : Config) (m : Fleet) (h frame : Rows 6) (idx : Epoch)
    (fb : Row) (q : Rows 6) (w : Word) : Prop where
  | initial {own : Rows 6} (heap : h=own ∪ frame) (dis : own.Disjoint frame)
      (archive : Archive c own m idx q fb) (empty : idx.tree.root=.empty)
      (unused : idx.tree.fresh=0) (blank : c.pages=∅)
  | resume (old : Endpoint c m h frame idx fb q w)

/-- The global precondition only inspects the symbolic tree. An initial pair
    creates its own page, so only the remaining endpoints count toward its tests. -/
def Accepts (c : Config) (idx : Epoch) (rs : List Report) : Prop :=
  if idx.tree.root=.empty then
    ∃r tail,rs=r::tail ∧ Allows c (Seek.Up.Flat.Feed.next c idx r) (endpoints tail)
  else Allows c idx (endpoints rs)

def test (K : ℕ) : Comparison (9+(width+K)) := .equal (slot (operand K 1)) (port 0)

def run (onSplit : Local) (K : ℕ) := Routine.branch (test K)
  (invoke K (firstPublish onSplit)) (program onSplit K)

def machine (onSplit : Local) (cursor : Fin K) (erase : Routine (9+(width+K)) 6) : Driver (width+K) :=
  ⟨Fin.natAdd width cursor,run onSplit K,erase⟩

theorem test_cold (root_ : s.extra (operand K 1)=c.root) (zero : s.reg (port 0)=.nil)
    (old : Archive c own m idx q fb) (empty : idx.tree.root=.empty) :
    (test K).target s=some true := by
  obtain ⟨_,dir,_⟩ := old.index.routing.rows
  rw [empty,Root.named,Directory] at dir
  have arg : s.reg (slot (operand K 1))=.nil := root_.trans dir
  simp [test,Comparison.target,arg,zero]

theorem test_warm (root_ : s.extra (operand K 1)=c.root) (zero : s.reg (port 0)=.nil)
    (old : Endpoint c m s.heap frame idx fb q w) :
    (test K).target s=some false ∧ idx.tree.root≠.empty := by
  obtain ⟨p,_,ptr,_⟩ := old.edge
  have arg : s.reg (slot (operand K 1))=.ptr p := root_.trans ptr
  obtain ⟨_,_,_,_,_,state,_⟩ := old.pages
  constructor
  · simp [test,Comparison.target,arg,zero]
  · rw [state.ready.root_];simp

end Unified

end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter.InPlace
