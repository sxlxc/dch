module

public import DCH.Hull.ChartBucketRisePatchPlate
import Mathlib.Tactic

/-! Recover the exact low, high and sidecar addresses from execution of the three record emissions. All three are disjoint from each other and from the reconstructed tree. -/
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

open NavigationSidecar (prepare parentArgs lowArgs finish)
open Merger.Physical.BridgeCode
open BTree.Addressed.DirectoryMachine (row)
open QueryPageMachine (fresh)

theorem plate_build (s : NavigationSidecar.Mem)
    (built : BuiltPage addr slot fb tag base s.heap st.dir w A)
    (ptr : s.reg 0=.ptr w) (arity : s.reg 23=.scalar (st.arity:ℝ))
    {after time peak} (call : NavigationSidecar.program.Runs s after time peak) :
    ∃p side lo hi,after.reg 0=.ptr lo ∧ after.reg 21=.ptr hi ∧ after.reg 22=.ptr side ∧
      Plate addr (Pin addr slot fb tag base) after.heap st p A side lo hi ∧
      side∉s.heap.keys ∧ lo∉s.heap.keys ∧ hi∉s.heap.keys := by
  obtain ⟨p,rd,lay,_⟩ := built
  let a := ((((((s.put 20 (.ptr p.node)).put 18 (.ptr p.low)).put 19 (.ptr p.high)).put 3 (.scalar 0)).put 4 (.ptr p.high)).put 5 (.ptr p.high)).put 6 .nil
  have first : NavigationSidecar.prepare.exec s=some a := by
    simp [NavigationSidecar.prepare,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,a,ptr,rd,wrapRow,BTree.Addressed.DirectoryMachine.row]
  let b := NavigationBuildMachine.states a
  let hi := QueryPageMachine.fresh s.heap
  obtain ⟨h,hr,kh,_⟩ := NavigationBuildMachine.emit_runs a
  let c := ((((b.put 21 (.ptr hi)).put 3 (.ptr p.node)).put 4 (.scalar (st.arity:ℝ))).put 5 .nil).put 6 (.ptr hi)
  have second : NavigationSidecar.parentArgs.exec b=some c := by
    simp [NavigationSidecar.parentArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,c,
      show b.reg 11=.ptr hi from rfl,show b.reg 20=.ptr p.node from rfl,show b.reg 23=.scalar (st.arity:ℝ) from arity]
  let side := QueryPageMachine.fresh b.heap
  let m := NavigationBuildMachine.states c
  obtain ⟨d,dr,kd,_⟩ := NavigationBuildMachine.emit_runs c
  let v := ((((m.put 22 (.ptr side)).put 3 (.scalar 0)).put 4 (.ptr p.low)).put 5 (.ptr p.low)).put 6 (.ptr side)
  have third : NavigationSidecar.lowArgs.exec m=some v := rfl
  let lo := QueryPageMachine.fresh m.heap
  let t := NavigationBuildMachine.states v
  obtain ⟨l,lr,kl,_⟩ := NavigationBuildMachine.emit_runs v
  let cell := ρ (.ptr p.node) (.scalar (st.arity:ℝ)) (.ptr lo) (.ptr hi)
  let out : NavigationSidecar.Mem := ⟨Function.update t.reg 0 (.ptr lo),t.heap.insert side cell⟩
  have old : t.heap.lookup side=some (ρ (.ptr p.node) (.scalar (st.arity:ℝ)) .nil (.ptr hi)) := kl _ _ dr
  have install : Function.update (ρ (.ptr p.node) (.scalar (st.arity:ℝ)) .nil (.ptr hi)) 2 (.ptr lo)=cell := by
    funext j;fin_cases j <;> rfl
  have last : NavigationSidecar.finish.exec t=some out := by
    simp [NavigationSidecar.finish,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,out,show t.reg 22=.ptr side from rfl,
      show t.reg 11=.ptr lo from rfl,old,install]
  have pass : Kept b.heap out.heap := by
    intro i record read
    have ne : i≠side := fun eq => unused _ (eq ▸ Finmap.mem_of_lookup_eq_some read)
    exact (Finmap.lookup_insert_of_ne _ ne).trans (kl _ _ (kd _ _ read))
  have prior : Kept s.heap out.heap := fun i r hit => pass _ _ (kh i r hit)
  have sh : side≠hi := fun eq => (show side∉b.heap.keys from unused _) (eq ▸ Finmap.mem_of_lookup_eq_some hr)
  have ls : lo≠side := fun eq => (show lo∉m.heap.keys from unused _) (eq ▸ Finmap.mem_of_lookup_eq_some dr)
  have lh : lo≠hi := fun eq => (show lo∉m.heap.keys from unused _) (eq ▸ kept_keys kd (Finmap.mem_of_lookup_eq_some hr))
  have freshS : side∉s.heap.keys := fun hit => unused b.heap (kept_keys kh hit)
  have freshL : lo∉s.heap.keys := fun hit => unused m.heap (kept_keys kd (kept_keys kh hit))
  have freshH : hi∉s.heap.keys := unused _
  have run := Routine.seq_runs 0 (NavigationSidecar.prepare.sound 0 first).1 (Routine.seq_runs 0 h (Routine.seq_runs 0 (NavigationSidecar.parentArgs.sound 0 second).1
    (Routine.seq_runs 0 d (Routine.seq_runs 0 (NavigationSidecar.lowArgs.sound 0 third).1 (Routine.seq_runs 0 l (NavigationSidecar.finish.sound 0 last).1)))))
  rw [PairPage.identical call run]
  refine ⟨p,side,lo,hi,rfl,rfl,rfl,⟨lay.move ?_ (fun _ _ _ _ x => x),Finmap.lookup_insert _,
    (Finmap.lookup_insert_of_ne _ ls).trans lr,pass _ _ hr,⟨ls.symm,sh,lh⟩,fun hit => freshS (lay.live hit),
    fun hit => freshL (lay.live hit),fun hit => freshH (lay.live hit)⟩,freshS,freshL,freshH⟩
  intro i hit
  obtain ⟨val,found⟩ := Finmap.mem_iff.mp (lay.live hit)
  exact (prior _ _ found).trans found.symm

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
