module

public import DCH.Hull.ChartBucketRisePatchPlateBuild
import Mathlib.Tactic

/-! Reconstruct a complete private writable footprint from the actual 41-register historical refresh. All child bindings remain in the external source heap. -/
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

theorem plate_refresh (s : NavigationRefresh.Mem)
    (old : Stored (fun c => addr c.data) s.heap (directory st.dir) root)
    (ptr : s.reg 0=.ptr root) (arity : s.reg 40=.scalar (st.arity:ℝ)) (canon : Canonical st.dir)
    (bounds : ∀e∈PageCollectMachine.items st.dir,Bounds addr slot fb tag base e) (keep : Kept base s.heap)
    {after time peak} (call : NavigationRefresh.program.Runs s after time peak) :
    ∃p A side lo hi,after.reg 0=.ptr lo ∧ after.reg 21=.ptr hi ∧ after.reg 22=.ptr side ∧
      Plate addr (Pin addr slot fb tag base) after.heap st p A side lo hi ∧
      Disjoint (sideArea A side lo hi) s.heap.keys := by
  obtain ⟨m,j,run,arg,made,k,_⟩ := NavigationTraversal.rebuild_runs addr slot (s.base (K:=1)) st.dir
    old ptr canon (fun e he => (bounds e he).mono keep)
  obtain ⟨i,A,j_,built,off⟩ := NavigationTraversal.rebuild_areas addr slot (s.base (K:=1)) st.dir old ptr canon bounds keep run
  obtain rfl := Word.ptr.inj (j_.symm.trans arg)
  let b := m.extend (s.extra (K:=1) (R:=40))
  have walk := NavigationTraversal.rebuild.bank_runs (s.extra (K:=1) (R:=40)) run
  rw [Store.extend_base] at walk
  let v := b.put 23 (.scalar (st.arity:ℝ))
  have prep : NavigationRefresh.arityArg.exec b=some v := by
    simp [NavigationRefresh.arityArg,assign,Script.exec,Atom.exec,Assignment.eval,v,
      show b.reg 40=.scalar (st.arity:ℝ) from arity]
  obtain ⟨a,_,_,_,emit_,_,_,_,_,_,_⟩ := NavigationSidecar.make_runs addr slot (v.base (K:=9)) st made arg rfl
  obtain ⟨p,side,lo,hi,left,right,root_,plate,fs,fl,fh⟩ :=
    plate_build (st:=st) (v.base (K:=9)) built arg rfl emit_
  have install := NavigationSidecar.program.bank_runs (v.extra (K:=9) (R:=32)) emit_
  rw [Store.extend_base] at install
  have final_ := Routine.seq_runs 0 walk (Routine.seq_runs 0 (NavigationRefresh.arityArg.sound 0 prep).1 install)
  rw [PairPage.identical call final_]
  refine ⟨p,A,side,lo,hi,left,right,root_,plate,?_⟩
  rw [sideArea,Finset.disjoint_insert_left,Finset.disjoint_insert_left,Finset.disjoint_insert_left]
  exact ⟨fun hit => fs (kept_keys k hit),fun hit => fl (kept_keys k hit),fun hit => fh (kept_keys k hit),off⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
