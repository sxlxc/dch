module

public import DCH.Hull.ChartSlotGrovePrepared
import Mathlib.Tactic

/-! The delayed sweep and the eager cleanup use the same rooted forest. Their output pointers and retained rows agree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


variable {x y z : Group.Cell} {xs ys zs : List Group.Cell} {a b n : ℕ} {s t : Group.Native.Work}

open Merger.Physical.BridgeCode (Script Atom ops assign)

variable {dest : Group.Cell} {m k_ : Rows 6} {e : RecordFields.Extra 3}

open Lift Lift.Delayed

theorem cleanup_runs (s : Group.Native.Work) {ids : List ℕ} (unique : ids.Nodup)
    (scratch : Scratch s.heap ids) (start : s.reg 19=Arena.front ids .nil)
    (q : Root d s.heap out.lines (s.reg 13)) :
    ∃t y,(defer cleanup).Runs s t (4*ids.length+6) s.size ∧
      cleanup.Runs s y (4*ids.length+6) s.size ∧
      y.heap=Arena.clearedRows s.heap ids ∧ Tombstones s.heap t.heap ids ∧
      t.reg 13=s.reg 13 := by
  obtain ⟨y,native,rows,_⟩ := Group.Native.cleanup_runs s (out:=out) unique scratch start q
  let u := (s.put 16 (s.reg 19)).put 19 .nil
  have ev : redirect.exec s=some u := by
    simp [redirect,Merger.Physical.BridgeCode.ops,Merger.Physical.BridgeCode.Script.exec,
      Merger.Physical.BridgeCode.Atom.exec,Assignment.eval,u,Store.put]
  obtain ⟨t,run,changed,port⟩ := sweep_runs u unique scratch.chain start rfl
  rw [cleanup,defer_seq,defer_eq (RecordFields.script_effect true redirect 11)]
  refine ⟨t,y,(Routine.seq_runs 11 (redirect.sound 11 ev).1 run).mono
    (by change 4+1+_≤_;omega) (max_le le_rfl le_rfl),native,rows,changed,port⟩

theorem finish_runs (hs : Merger.Spec op rep φ C) (u : Group.Wide) (saved : Fin 7 → Word)
    (job : Job m u.base xs zs dest b)
    (old : List.Forall₂ (LeafAt hs ranks d (RecordFields.heap e m)) (xs.map Group.Cell.value) bs)
    {n : ℕ} (order : Evaluate (BlockState.primary hs) xs bs zs dest out n)
    (aligned : Lift.Balance.Aligned bs) :
    ∃t y,(defer finish).Runs (lift u e saved) t (134*n+8*zs.length+31) (u.size+3*n) ∧
      finish.Runs (lift u e saved) y (134*n+8*zs.length+31) (u.size+3*n) ∧
      Extends (RecordFields.heap e m) t.heap ∧ Extends y.heap t.heap ∧ Rooted hs ranks d t.heap (t.reg 13) out := by
  let s := lift u e saved
  obtain ⟨v,exec_,head,changed,live,i,A,at_,tree⟩ :=
    Grove.perform_runs hs s order aligned (ofJob job (resident old)) (prepared u job old)
      (fun _ h => List.mem_toFinset.mpr (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_append_right _ h)))) job.result job.next
      (last_link job.order job.buffer.line)
  have scratch := scratch_of job.buffer.line job.buffer.hole (e:=e) changed
  have ptr : v.reg 19=Arena.front ((xs++zs).map Group.Cell.addr++[b]) .nil := by
    rw [head,Arena.front_append]
    exact job.begin_
  obtain ⟨t,y,delay,free,rows,data,after_⟩ :=
    Grove.cleanup_runs v (out:=out) job.buffer.fresh scratch ptr (tree.current.rootAt at_)
  have size : s.size=u.size := lift_size u e saved
  have time : 134*n+16+1+(4*((xs++zs).map Group.Cell.addr++[b]).length+6)≤134*n+8*zs.length+31 := by
    rw [List.length_append,List.length_map,List.length_append,←job.count,List.length_singleton]
    omega
  have cap : max (s.size+3*n) v.size ≤ u.size+3*n := by have := exec_.output_size;omega
  rw [finish,defer_seq,defer_eq checked_perform]
  exact ⟨t,y,(Routine.seq_runs 11 exec_ delay).mono time cap,
    (Routine.seq_runs 11 exec_ free).mono time cap,
    (restored job.buffer changed).trans data.extends_,rows.symm ▸ data.extends_,live,i,A,
    after_.trans at_,(tree.clear scratch).extend data.extends_⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
