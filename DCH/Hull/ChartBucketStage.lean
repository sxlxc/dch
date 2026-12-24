module

public import DCH.Hull.ChartBucketPublish
import Mathlib.Tactic

/-! Five registers hold the arguments needed across the adjustment and
density routines. The original owner is captured from the actual list
before any reclassification. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Write
open PointerMachine HeapFrame IntervalTree
open IntervalTree.Sentinels.Symbolic.RecordKeys
open Merger.Physical.BridgeCode (Script ops Atom assign)
open scoped Classical

abbrev R := PageKeyMachine.Width+47
abbrev Mem := Store (R+5) 6
abbrev Text := Script (R+5) 6
abbrev Prog := Routine (R+5) 6
def arg (i : Fin 47) : Fin (R+5) := Fin.castAdd 5 (NavigationRoute.port i)
def aux (j : Fin 5) : Fin (R+5) := Fin.natAdd R j
def main (s : Mem) := s.base (K:=5)

@[simp] theorem arg_ne_aux (i : Fin 47) (j : Fin 5) : arg i≠aux j := by
  intro eq
  have h := congrArg Fin.val eq
  change (NavigationRoute.port i).val=R+j.val at h
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (NavigationRoute.port i).isLt (Nat.le_add_right R j.val)) h

@[simp] theorem aux_ne_arg (i : Fin 5) (j : Fin 47) : aux i≠arg j := Ne.symm (arg_ne_aux j i)

@[simp] theorem aux_inj {i j} : aux i=aux j ↔ i=j := by simp [aux]
@[simp] theorem arg_inj {i j} : arg i=arg j ↔ i=j := by simp [arg,NavigationRoute.port]
@[simp] theorem high (u : Full) (a : Fin 5→Word) (i : Fin 5) :
    (u.extend a).reg (aux i)=a i := by simp [Store.extend,aux]

def prefetch : Text := .seq (ops [.assignment (.copy (arg 0) (aux 0)),.assignment (.clear (aux 1)),
  .read (arg 0) 0 (aux 2),.read (aux 2) 2 (aux 2)])
  (.seq (.branch (.equal (aux 2) (aux 1)) .skip (.atom (.read (aux 2) 3 (aux 2))))
    (assign (.copy (arg 1) (aux 1))))

def saved (s : Mem) (owner : Word) :=
  ((s.put (aux 0) (s.reg (arg 0))).put (aux 2) owner).put (aux 1) (s.reg (arg 1))

def reload : Text := ops [.assignment (.copy (aux 0) (arg 0)),.assignment (.copy (aux 1) (arg 1)),
  .assignment (.copy (aux 2) (arg 44))]

def restored (s : Mem) :=
  ((s.put (arg 0) (s.reg (aux 0))).put (arg 1) (s.reg (aux 1))).put (arg 44) (s.reg (aux 2))

def stage : Prog :=
  .seq (arg 46) (prefetch.code (arg 46)) (.seq (arg 46) (adjust.bank 5) (reload.code (arg 46)))

theorem main_saved (s : Mem) (owner : Word) : main (saved s owner)=main s := by
  have ne (j : Fin R) (i : Fin 5) : Fin.castAdd 5 j≠aux i := by
    intro eq
    have h := congrArg Fin.val eq
    change j.val=R+i.val at h
    omega
  simp [main,Store.base,saved,Store.put,ne]

variable {c : Config} {m : Fleet} {epoch : Epoch} {i : ℕ}

private theorem prefetch_runs (s : Mem) (old : At c s.heap m epoch) (line : c.line i)
    (ptr : s.reg (arg 0)=.ptr (c.registry.nodes.address (.line i))) :
    (prefetch.code (arg 46)).Runs s
      (saved s (Registry.Native.page c.registry (epoch.db.links.actual.owner i))) 13 s.size := by
  obtain ⟨row,rd,ports⟩ := old.joint.registry.descriptors _ line
  have link := old.joint.registry.lanes .actual _ line
  change s.heap.lookup (c.registry.link .actual (.line i))=some _ at link
  have comp : prefetch.exec s=some (saved s (Registry.Native.page c.registry (epoch.db.links.actual.owner i))) := by
    cases eq : epoch.db.links.actual.owner i with
    | none =>
      simp [prefetch,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,assign,ptr,rd,
        show row 0=_ from ports .actual,link,Incidence.Native.values,Incidence.Native.aux,eq,
        Incidence.Native.ownerWord,Registry.Native.page,Registry.Native.Lane.get,Store.put,saved,
        Function.update_comm (show aux 2≠aux 1 by simp)]
    | some u =>
      have head := old.joint.registry.lanes .actual _ (old.joint.registry.room .actual i u eq)
      change s.heap.lookup (c.registry.link .actual (.head u))=some _ at head
      simp [prefetch,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,assign,ptr,rd,
        show row 0=_ from ports .actual,link,Incidence.Native.values,Incidence.Native.aux,eq,head,
        Incidence.Native.ownerWord,Registry.Native.page,Registry.Native.Lane.get,Store.put,saved,
        Registry.Native.Directory.sites,Registry.Native.Directory.tail,
        Function.update_comm (show aux 2≠aux 1 by simp)]
  exact (prefetch.sound (arg 46) comp).1

theorem reload_exec (s : Mem) : reload.exec s=some (restored s) := by
  simp [reload,restored,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]

theorem stage_runs {N : ℕ} (bound : NavigationCompare.clock≤N)
    (s : Mem) (old : At c s.heap m epoch) (line : c.line i)
    (ptr : s.reg (arg 0)=.ptr (c.registry.nodes.address (.line i))) (d : Request)
    (ok : Inputs c epoch i (main s) (packet c d)) :
    let act := effect c epoch i (packet c d)
    ∃t b k,Executed c s t m b stage (changed c epoch i d) k
      (c.space s.heap m+act.reserve c epoch i) (2*N+83+act.allowance c epoch i) 7 ∧
      t.reg (arg 0)=s.reg (arg 0) ∧ t.reg (arg 1)=s.reg (arg 1) ∧
      t.reg (arg 44)=Registry.Native.page c.registry (epoch.db.links.actual.owner i) ∧
      t.reg (aux 0)=s.reg (arg 0) ∧ t.reg (aux 3)=s.reg (aux 3) ∧ t.reg (aux 4)=s.reg (aux 4) := by
  let a := saved s (Registry.Native.page c.registry (epoch.db.links.actual.owner i))
  obtain ⟨v,b,k,go⟩ := adjust_runs bound (main s) old line ptr _ ok
  let z := v.extend (a.extra (K:=5))
  have first := prefetch_runs s old line ptr
  have mid := adjust.bank_runs (a.extra (K:=5)) go.run
  rw [← main_saved s (Registry.Native.page c.registry (epoch.db.links.actual.owner i)),main,Store.extend_base] at mid
  have last := (reload.sound (arg 46) (reload_exec z)).1
  have run := Routine.seq_runs (arg 46) first (Routine.seq_runs (arg 46) mid last)
  have sz : s.size≤c.space s.heap m := old.space
  have end_ : z.size≤c.space s.heap m+(effect c epoch i (packet c d)).reserve c epoch i := go.run.output_size
  refine ⟨restored z,b,k+21,⟨run.mono (by change 13+1+(k+1+6)≤_;omega) ?_,
    go.transition,go.ready,go.space,?_⟩,?_⟩
  · change max s.size (max (c.space s.heap m+_) z.size) ≤ _
    omega
  · have := go.paid;omega
  · simp [restored,z,a,Store.extra,saved,Store.put,←show aux = Fin.natAdd R from rfl]

end DCH.Primal.Physical.ChartIndex.Buckets.Write
