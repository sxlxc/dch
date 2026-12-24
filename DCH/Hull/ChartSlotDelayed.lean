module

public import DCH.Hull.ChartSlotTombstone
import Mathlib.Tactic

/-! Given the same prepared queue, compare the native eager cleanup
and the tombstone sweep. The latter extends the former on every
surviving record and returns the same counted root. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Delayed
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Slot.Primary (Root Present)
open Outer (Block)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {a b : ℕ} {root : Cell} {xs zs : List Cell} {out : Block rep} {bs : List (Block rep)}
  {m : Rows 6} {e : RecordFields.Extra 3}

theorem cleanup_runs (s : Group.Native.Work) {ids : List ℕ} (unique : ids.Nodup)
    (scratch : Scratch s.heap ids) (start : s.reg 19=Arena.front ids .nil)
    (q : Root d s.heap out.lines (s.reg 13)) :
    ∃t y,(defer cleanup).Runs s t (4*ids.length+6) s.size ∧
      cleanup.Runs s y (4*ids.length+6) s.size ∧
      y.heap=Arena.clearedRows s.heap ids ∧ Tombstones s.heap t.heap ids ∧
      Nonempty (Root d t.heap out.lines (t.reg 13)) := by
  obtain ⟨y,native,rows,_⟩ := Group.Native.cleanup_runs s (out:=out) unique scratch start q
  let u := (s.put 16 (s.reg 19)).put 19 .nil
  have ev : redirect.exec s=some u := by
    simp [redirect,Merger.Physical.BridgeCode.ops,Merger.Physical.BridgeCode.Script.exec,
      Merger.Physical.BridgeCode.Atom.exec,Assignment.eval,u,Store.put]
  obtain ⟨t,run,changed,port⟩ := sweep_runs u unique scratch.chain start rfl
  rw [cleanup,defer_seq,defer_eq (RecordFields.script_effect true redirect 11)]
  refine ⟨t,y,(Routine.seq_runs 11 (redirect.sound 11 ev).1 run).mono
    (by change 4+1+_≤_;omega) (max_le le_rfl le_rfl),native,rows,changed,?_⟩
  rw [port]
  exact ⟨(afterRelease scratch q).move changed.extends_ (fun _ _ => rfl)⟩

theorem finish_runs (hs : Merger.Spec op rep φ C) (u : Group.Wide) (saved : Fin 7 → Word)
    (job : Job m u.base xs zs root b)
    (old : List.Forall₂ (Resident d (RecordFields.heap e m)) (xs.map Cell.value) bs)
    {n : ℕ} (order : Evaluate (BlockState.primary hs) xs bs zs root out n) :
    ∃t y,(defer finish).Runs (lift u e saved) t (134*n+8*zs.length+31) (u.size+3*n) ∧
      finish.Runs (lift u e saved) y (134*n+8*zs.length+31) (u.size+3*n) ∧
      Extends (RecordFields.heap e m) t.heap ∧ Extends y.heap t.heap ∧ Present out ∧
      Nonempty (Root d t.heap out.lines (t.reg 13)) := by
  let s := lift u e saved
  obtain ⟨v,exec_,head,changed,present,⟨q⟩⟩ :=
    perform_runs hs s order (ofJob job old) job.result job.next
      (last_link job.order job.buffer.line)
  have scratch := scratch_of job.buffer.line job.buffer.hole (e:=e) changed
  have ptr : v.reg 19=Arena.front ((xs++zs).map Cell.addr++[b]) .nil := by
    rw [head,Arena.front_append]
    exact job.begin_
  obtain ⟨t,y,delay,free,rows,data,after_⟩ :=
    cleanup_runs v (out:=out) job.buffer.fresh scratch ptr q
  have size : s.size=u.size := lift_size u e saved
  have time : 134*n+16+1+(4*((xs++zs).map Cell.addr++[b]).length+6)≤134*n+8*zs.length+31 := by
    rw [List.length_append,List.length_map,List.length_append,←job.count,List.length_singleton]
    omega
  have cap : max (s.size+3*n) v.size ≤ u.size+3*n := by have := exec_.output_size;omega
  rw [finish,defer_seq,defer_eq checked_perform]
  exact ⟨t,y,(Routine.seq_runs 11 exec_ delay).mono time cap,
    (Routine.seq_runs 11 exec_ free).mono time cap,
    (restored job.buffer changed).trans data.extends_,rows.symm ▸ data.extends_,present,after_⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Delayed
