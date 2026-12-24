module
public import DCH.Unified.Merger.ColumnRay.Changes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical
open DisjointCoreFront CertRefine PerturbCmp SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan

def sitePort (back : Bool) : Fin 32 := if back then 10 else 11
def itemPort (back : Bool) : Fin 32 := if back then 31 else 28
def arm (back : Bool) : Step R_tp 10 := .seqList [
  .copy (high (sitePort back)) (port 0),.read (high (itemPort back)) payloadField (port 1),
  .write (port 0) (outer back) (port 1)]

def Shot.armed (j : Shot) (back : Bool) (cur : Word) (h : Rows) :=
  h.insert j.site.addr (j.header (j.startL back cur) (j.startR back cur))

def Aim (s : StoreCol) (j : Shot) (back : Bool) (cur : Word) :=
  bankRegs s (sitePort back) = .ptr j.site.addr ∧
    ∃ i row, bankRegs s (itemPort back) = .ptr i ∧
      s.heap.lookup i = some row ∧ row payloadField = cur

variable {s : StoreCol} {j : Shot} {back : Bool} {cur : Word}

theorem arm_runs (pr : Present s.heap j back) (aim : Aim s j back cur) :
    ∃ t, ((arm back).toRoutine (port 27)).Runs s t 5 s.size ∧
      t.heap = j.armed back cur s.heap ∧ saved t = saved s ∧ (low t).reg 0 = .ptr j.site.addr := by
  obtain ⟨hd,i,row,at_,lk,pay⟩ := aim
  let u := s.put (port 0) (.ptr j.site.addr)
  let y := u.put (port 1) cur
  let t : StoreCol := ⟨y.reg,j.armed back cur s.heap⟩
  have g : u.reg (high (itemPort back)) = .ptr i :=
    (Function.update_of_ne (apart _ _) ..).trans at_
  have p : y.reg (port 0) = .ptr j.site.addr :=
    Function.update_of_ne (Fusion.ports (i:=0) (j:=1) (by decide)) cur u.reg
  have eq : Function.update (j.header j.l j.r) (outer back) cur =
      j.header (j.startL back cur) (j.startR back cur) := by
    funext i;cases back <;> fin_cases i <;> rfl
  have first : (Step.copy (high (sitePort back)) (port 0)).exec s = some u := by
    change s.reg (high (sitePort back)) = _ at hd
    simp [Step.exec,u,hd]
  have second : (Step.read (high (itemPort back)) payloadField (port 1)).exec u = some y := by
    rw [Step.exec_read _ _ _ g lk,pay]
  have ex : (arm back).exec s = some t := by
    refine Step.exec_seq first (Step.exec_seq second ?_)
    change (Step.write (port 0) (outer back) (port 1)).exec y = _
    rw [Step.exec_write _ _ _ p pr.site]
    change some (Store.mk y.reg (s.heap.insert j.site.addr
      (Function.update (j.header j.l j.r) (outer back) cur))) = _
    rw [eq];rfl
  refine ⟨_,(Step.sound _ _ ex).1,rfl,?_,p⟩
  funext i
  change y.reg (slot i) = s.reg (slot i)
  simp [y,u,Store.put,apart]

theorem bank_keep {t : StoreCol} (e : saved t = saved s) : bankRegs t = bankRegs s :=
  funext fun _ => congrFun e _

theorem Changes.contains {ids : List ℕ} {h g f : Rows} (c : Changes ids h g)
    (sub : Seed.Contains f h) (off : ∀ i ∈ ids, i ∉ f) : Seed.Contains f g := by
  intro i row lk
  rw [c.read (fun m => off _ m (Finmap.mem_of_lookup_eq_some lk)),sub _ _ lk]

end DCH.Unified.Merger.ColumnRay
