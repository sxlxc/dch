module
public import DCH.Unified.Merger.ColumnRay.SimRace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {H : ℕ} {tree : NTree H} {wall : Bool} {o f : Rows} {x : ℝ} {q : Query}
  {s : StoreCol} {h i : ℕ}

def firstFinger : Step R_tp 10 := .copy (high 24) (cell rItem)
def lastFinger : Step R_tp 10 := .seq (.copy (cell reg5) (high 27)) (.copy (high 25) (cell rItem))
def seekCode (w : Bool) : Program := .seq (port 27) (firstFinger.toRoutine (port 27)) <|
  .seq (port 27) (machine initSim w) <| .seq (port 27) (lastFinger.toRoutine (port 27)) <|
  .seq (port 27) (machine initSim w) <| .seq (port 27) (raceCode w) (down w)
def seekFee (w : Bool) := 12 + 2*price initSim w + 4*fee w + 2*downFee w

theorem seekCode_runs {n : ℕ} (c : Context wall o f x q s) (ctx : SearchCtx tree o x)
    (ne : 0 < tree.inOrder.length)
    (l : bankRegs s 24 = .ptr (tree.inOrder[0]'ne).addr)
    (r : bankRegs s 25 = .ptr (tree.inOrder[tree.inOrder.length-1]'(by omega)).addr)
    (near : predIdx tree.inOrder x + 1 ≤ n ∨
      Nat.dist (tree.inOrder.length-1) (predIdx tree.inOrder x) + 1 ≤ n) :
    ∃ t, (seekCode wall).Runs s t (seekFee wall*(1+Nat.log 2 n)) s.size ∧ Fixed s t ∧
      t.reg (cell rItem) = predWord tree.inOrder x := by
  let u := s.put (cell rItem) (bankRegs s 24)
  have prep : (firstFinger.toRoutine (port 27)).Runs s u 1 s.size := (Step.sound _ _ rfl).1
  have ku : Same s u := ⟨rfl,keep_put ..⟩
  have a0 : image x u rItem = bankRegs s 24 := by
    rw [image_get (by decide : rItem ≠ rKey)];exact Function.update_self ..
  obtain ⟨a,i,_,ex,da,ia⟩ := searchInitStep_exec (frame:=∅) ctx ne (a0.trans l) (image_key ..)
  obtain ⟨v,one,kv,rfl⟩ := simulate initSim (c.move ku) ex
  let y := (v.put (high 27) (v.reg (cell reg5))).put (cell rItem) (bankRegs v 25)
  have copy : (lastFinger.toRoutine (port 27)).Runs v y 3 v.size :=
    (Step.sound _ _ (by simp only [lastFinger,Step.exec,Option.bind_some,y,Store.put,
      Function.update_of_ne (show high 25 ≠ high 27 from Fusion.slots_ne (by decide))];rfl)).1
  have ky : Fixed v y := by
    refine ⟨rfl,?_⟩
    intro j hj
    unfold y;rw [keep_put]
    exact Function.update_of_ne (show high j ≠ high 27 from
      Fusion.slots_ne (fun eq => hj (Fin.ext eq))) ..
  have wait : bankRegs y 27 = image x v reg5 := by
    unfold y;rw [keep_put,image_get (by decide : reg5 ≠ rKey)]
    change Function.update _ (high 27) _ (high 27) = _
    rw [Function.update_self]
  have a1 : image x y rItem = bankRegs s 25 := by
    rw [image_get (by decide : rItem ≠ rKey),←ku.bank,←kv.bank];exact Function.update_self ..
  obtain ⟨b,j,_,ex,db,ib⟩ := searchInitStep_exec (frame:=∅) (idx:=tree.inOrder.length-1)
    ctx (by omega) (a1.trans r) (image_key ..)
  have cy := ((c.move ku).move kv).shift ky
  obtain ⟨z,two,kz,rfl⟩ := simulate initSim cy ex
  have near' : Nat.dist b (predIdx tree.inOrder x) ≤ n ∨
      Nat.dist a (predIdx tree.inOrder x) ≤ n := by unfold Nat.dist at *;omega
  obtain ⟨p,m,j,go,kp,br,lim⟩ := raceCode_runs (cy.move kz) ctx ib ia
    ((congrFun kz.bank 27).trans wait) (by unfold Limit;omega) (by unfold Limit;omega)
    (by omega) near'
  obtain ⟨t,tail,kt,ans⟩ := down_runs ((cy.move kz).shift kp) ctx br
  have run := Routine.seq_runs (port 27) prep (Routine.seq_runs (port 27) one
    (Routine.seq_runs (port 27) copy (Routine.seq_runs (port 27) two (Routine.seq_runs (port 27) go tail))))
  refine ⟨_,run.mono ?_ (by simp [kp.size,kz.size,ky.size,kv.size,ku.size]),
    (ku.trans kv).fixed.trans (ky.trans (kz.fixed.trans (kp.trans kt.fixed))),ans⟩
  have le := Nat.mul_le_mul_left (downFee wall) lim
  simp only [seekFee,Nat.mul_add,Nat.add_mul,mul_one,zero_add,Nat.sub_zero,
    Nat.mul_assoc,Nat.mul_left_comm (fee wall) 2,Nat.mul_comm (fee wall) 4] at le ⊢
  omega

end DCH.Unified.Merger.ColumnRay.Exact
