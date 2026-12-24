module

public import DCH.Hull.ChartGroupCombine
import Mathlib.Tactic

/-! A single FIFO traversal produces the binary joins. It needs no
rank arithmetic or tree search, and it leaves every argument reachable. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

theorem reductions_runs (s : Mem) (buf : Buffer frame s.heap (ys++xs) a)
    (cur : Cursor s a xs) (n : ℕ) (len : xs.length=n+1) :
    ∃t b zs root,reductions.Runs s t (19*n+1) (s.size+n) ∧ Held s t ∧
      Buffer frame t.heap ((ys++xs)++zs) b ∧ t.reg 0=.ptr root.addr ∧
      Order xs zs root ∧ zs.length=n ∧ atHead zs b=.ptr a := by
  induction n generalizing s ys xs a with
  | zero =>
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    exact ⟨s,a,[],x,Routine.while_done cur.last,⟨rfl,rfl,rfl⟩,
      by simpa using buf,cur.current,.done x,rfl,rfl⟩
  | succ n ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      cases xs with
      | nil => simp at len
      | cons y xs =>
        let v := fork a x y
        obtain ⟨u,go,held,new_,c⟩ := combine_runs s buf cur
        have newBuf : Buffer frame u.heap ((ys++[x,y])++(xs++[v])) (nextId s) := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append,v] using new_
        obtain ⟨t,b,zs,root,loop,kept,final,ptr,ord,size,_⟩ :=
          ih u newBuf c (by simp at len; simp [len])

        have all_ := Routine.while_step (reg:=11) (cur.more buf) go loop
        refine ⟨t,b,v::zs,root,all_.mono (by omega) ?_,held.trans kept,?_,ptr,
          .step a ord,by simp [size],rfl⟩
        · have := go.output_size;omega
        · simpa only [List.append_assoc,List.cons_append,List.nil_append] using final

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
