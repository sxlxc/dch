module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSite
import Mathlib.Tactic

/-! Traverse the pile through the next pointer, replacing each splitter in place. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open CertRefine hiding Program Mem Row
open FingerTree24Mut (Step)
open SplitterFast TwoPhaseEngine Fusion
open DCH.Unified.JoinDelete
open scoped Classical

variable {s t : State} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

abbrev cursor := slot (arg 9)

def get : Step R_tp 10 := .read cursor 4 (port 0)
def put : Step R_tp 10 :=
  .seq (.write cursor 4 (port 0)) (.seq (.copy cursor (port 1))
    (.seq (.read cursor 1 cursor) (.clear (port 0))))
def step : Machine :=
  .seq (port 27) (get.toRoutine (port 27))
    (.seq (port 27) (program.bank R_core) (put.toRoutine (port 27)))

theorem put_runs {phi : ℕ} (g : Heap) (ptr : s.reg cursor = .ptr z.addr)
    (lk : s.heap.lookup z.addr = some (siteRow z p q)) :
    let y := revise z (s.reg (port 0)) phi g
    ∃ t, (put.toRoutine (port 27)).Runs s t 7 s.size ∧
      t.heap = s.heap.insert z.addr (siteRow y p q) ∧ t.reg (port 0) = .nil ∧
      t.reg (port 1) = .ptr z.addr ∧
      saved t = Function.update (saved s) (arg 9) q := by
  let y := revise z (s.reg (port 0)) phi g
  let u : State := ⟨s.reg,s.heap.insert z.addr (siteRow y p q)⟩
  let t := ((u.put (port 1) (.ptr z.addr)).put cursor q).put (port 0) .nil
  refine ⟨t,(Step.sound _ _ ?_).1,rfl,by simp [t,Store.put],by simp +decide [t,Store.put,cursor],?_⟩
  · simp +decide [put,Step.exec,ptr,lk,t,u,y,Store.put,header z _ p q phi g,Finmap.lookup_insert]
    rfl
  funext i
  by_cases eq : i = arg 9
  · subst i;simp [reg_saved,t,Store.put,cursor,apart]
  simp only [reg_saved,t,u,Store.put,cursor,Function.update_of_ne eq,
    Function.update_of_ne (slots_ne (Fin.val_ne_of_ne eq)),Function.update_of_ne (apart _ _)]

def extra (z : SiteData) := 2*z.entries.length+2

theorem step_runs (ptr : s.reg cursor = .ptr z.addr)
    (lk : s.heap.lookup z.addr = some (siteRow z p q))
    (clean : Clean s.heap z) (reg : Region s.heap f z.ids) :
    ∃ t y k, step.Runs s t k (s.size + extra z) ∧ Region t.heap f y.ids ∧
      Clean t.heap y ∧ t.heap.lookup y.addr = some (siteRow y p q) ∧ Change z y ∧
      t.reg (port 0) = .nil ∧ t.reg (port 1) = .ptr z.addr ∧
      saved t = Function.update (saved s) (arg 9) q ∧
      k + siteReserve y ≤ siteReserve z + fee + 10 := by
  let u := s.put (port 0) z.handle
  have read : (get.toRoutine (port 27)).Runs s u 1 s.size :=
    (Step.sound _ _ (by simp [get,Step.exec,ptr,lk,u];rfl)).1
  obtain ⟨g,sp,_⟩ := DisjointCoreFront.separate clean.tree
  obtain ⟨c,tree⟩ := clean.suspended.2
  have head : (low u).reg 0 = z.handle := by simp [reg_low,u,Store.put]
  rw [←head] at tree
  obtain ⟨v,a,phi,k,out⟩ := program_runs tree sp
  obtain ⟨w,go,eq,bank⟩ := lift_runs (s:=u) out.run
  rw [←eq] at out
  have key : saved w = saved s := by
    rw [bank];funext i;simp [reg_saved,u,Store.put,apart]
  have addr : w.reg cursor = .ptr z.addr := (congrFun key (arg 9)).trans ptr
  have hw : w.heap.lookup z.addr = some (siteRow z p q) :=
    (swapSplit out.part).read (((retained reg sp).2 _ List.mem_cons_self).trans lk)
  let y := revise z (w.reg (port 0)) phi a
  have after : Change z y := by
    refine ⟨_,_,_,rfl,out.safe,out.firm,?_⟩
    intro d tr
    rw [←head] at tr
    exact out.result d tr
  obtain ⟨t,wr,hp,nil,prev,bnk⟩ := put_runs (phi:=phi) a addr hw
  obtain ⟨live,ok,rd⟩ := changed clean lk reg sp out.part after
  have sz : s.size = (low u).size := rfl
  refine ⟨t,y,_,(Routine.seq_runs (port 27) read (Routine.seq_runs (port 27) go wr)).mono
    le_rfl ?_,by rw [hp];exact live,by rw [hp];exact ok,by rw [hp];exact rd,
    after,nil,prev,bnk.trans (by rw [key]),?_⟩
  · have := go.output_size
    unfold extra
    omega
  have := out.cost
  simp only [siteReserve,y,revise]
  omega

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
