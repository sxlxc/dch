module
public import DCH.Unified.Merger.ColumnRay.RealCut
public import DCH.Unified.Merger.ColumnRay.PaddedBuild
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
def route (w : Bool) (i j : Fin 32) : Program :=
  ifEq (high i) (high 26) ((Step.clear (high j)).toRoutine (port 27))
    (.seq (port 27) ((Step.copy (high i) (port 0)).toRoutine (port 27))
      (.seq (port 27) (compareAt w)
        ((Step.ifEq (port 14) (high 26) (.seq (.copy (high i) (high j)) (.clear (high i)))
          (.clear (high j))).toRoutine (port 27))))

theorem high_ne {i j} (h : i ≠ j) : high i ≠ high j :=
  Fusion.slots_ne (fun e => h (Fin.ext e))

variable {s : StoreCol} {q : Query} {f : Rows} {i j : Fin 32}
def keepL (p : Loc → Bool) (a : Option Loc) := a.filter p
def keepR (p : Loc → Bool) (a : Option Loc) := a.filter fun v => !p v

theorem route_runs {a : Option Loc} (w : Bool) (ne : i ≠ j)
    (ptr : bankRegs s i = addr a) (loc : ∀ v ∈ a, Locator f v)
    (nil : bankRegs s 26 = .nil) (args : q.loaded s) (ready : q.ready f)
    (sub : CertRefine.Seed.Contains f s.heap) :
    ∃ t, (route w i j).Runs s t (cmpFee w+9) s.size ∧ t.heap = s.heap ∧
      bankRegs t i = addr (keepL (test w q) a) ∧ bankRegs t j = addr (keepR (test w q) a) ∧
      ∀ k, k ≠ i → k ≠ j → bankRegs t k = bankRegs s k := by
  change s.reg (high i) = _ at ptr
  change s.reg (high 26) = _ at nil
  cases a with
  | none =>
    have go : ((Step.clear (high j)).toRoutine (port 27)).Runs s (s.put (high j) .nil) 1 s.size :=
      (Step.sound _ _ rfl).1
    have eq : s.reg (high i) = s.reg (high 26) := ptr.trans nil.symm
    exact ⟨_,(ifEq_true eq go).mono (by omega) (by simp),rfl,
      (Function.update_of_ne (high_ne ne) ..).trans ptr,Function.update_self ..,
      fun _ _ e => Function.update_of_ne (high_ne e) ..⟩
  | some v =>
    change s.reg (high i) = .ptr v.addr at ptr
    have neq : s.reg (high i) ≠ s.reg (high 26) := by rw [ptr,nil];simp
    let u := s.put (port 0) (s.reg (high i))
    have prep : ((Step.copy (high i) (port 0)).toRoutine (port 27)).Runs s u 1 s.size :=
      (Step.sound _ _ rfl).1
    have ku : saved u = saved s := by funext k;simp [Fusion.reg_saved,u,Store.put,apart]
    obtain ⟨y,call,hy,ky,bit⟩ := compareAt_runs (s:=u) w
      (by rw [Fusion.reg_low];simp [u,Store.put,ptr]) (loc v rfl)
      (Query.keep args (funext fun _ => congrFun ku _)) ready sub
    have same (k) : y.reg (high k) = s.reg (high k) := congrFun (ky.trans ku) _
    rw [Fusion.reg_low] at bit
    let fin : Step R_tp 10 := .ifEq (port 14) (high 26)
      (.seq (.copy (high i) (high j)) (.clear (high i))) (.clear (high j))
    have out : ∃ t, fin.exec y = some t ∧ t.heap = y.heap ∧
        bankRegs t i = addr (keepL (test w q) (some v)) ∧
        bankRegs t j = addr (keepR (test w q) (some v)) ∧
        ∀ k, k ≠ i → k ≠ j → bankRegs t k = bankRegs s k := by
      have form : ∀ (t : StoreCol) k, bankRegs t k = t.reg (high k) := fun _ _ => rfl
      cases e : test w q v <;> rw [e] at bit <;>
        simp [fin,Step.exec,bit,Shadow.bit,same,nil,ptr,form,Store.put,high_ne ne,high_ne ne.symm,
          keepL,keepR,Option.filter,e,addr,DCH.Unified.JoinDelete.optPtr] <;>
        intro k hi hj <;> simp [high_ne hi,high_ne hj,same]
    obtain ⟨t,ex,ht,ans⟩ := out
    have done : (fin.toRoutine (port 27)).Runs y t 4 y.size := (Step.sound _ _ ex).1
    have go := Routine.seq_runs (port 27) prep (Routine.seq_runs (port 27) call done)
    exact ⟨_,(ifEq_false neq go).mono (by omega) (by simp [Store.size,hy,u,Store.put]),ht.trans hy,ans⟩

end DCH.Unified.Merger.ColumnRay.Exact
