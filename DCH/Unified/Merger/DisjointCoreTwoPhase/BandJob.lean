module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.DirectCandidate
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackBranch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
open scoped Classical

structure BandJob where
  addr : ℕ
  lo : BoundRec
  hi : BoundRec
  startL : Word
  startR : Word

def BandJob.raw (j : BandJob) (w : Word) : TieBookWrapper.Row :=
  ![j.startL,w,.ptr j.lo.addr,.ptr j.hi.addr,j.startR,.nil,.nil,.ptr j.lo.addr,.nil,.nil]

def BandJob.packed (j : BandJob) (w next : Word) : TieBookWrapper.Row :=
  ![j.startL,w,.ptr j.lo.addr,.ptr j.hi.addr,j.startR,.nil,.ptr j.addr,.ptr j.lo.addr,.nil,next]

variable {s : State} {j : BandJob} {w next : Word}

theorem pack_band (cur : saved s (arg 3) = .ptr j.addr) (zero : saved s (arg 9) = .nil)
    (lk : s.heap.lookup j.addr = some (j.raw w)) (diff : j.addr ≠ j.lo.addr) :
    ∃ t, packBody.Runs s t 16 s.size ∧
      t.heap = s.heap.insert j.addr (j.packed w (saved s (cell 25))) ∧
      saved t (arg 3) = w ∧ saved t (cell 25) = .ptr j.addr ∧
      ∀ i, i ≠ arg 3 → i ≠ cell 25 → saved t i = saved s i := by
  let v := s.put (port 0) (.ptr j.lo.addr)
  let u := v.put (port 1) .nil
  let t : State := ⟨(((u.put (port 0) (.ptr j.addr)).put (slot (arg 3)) w).put
    (slot (cell 25)) (.ptr j.addr)).reg,s.heap.insert j.addr (j.packed w (saved s (cell 25)))⟩
  have bank : saved u = saved s := by
    funext i;simp only [reg_saved,u,v,Store.put,Function.update_of_ne (apart _ _)]
  have pos : v.reg (port 0) = .ptr j.lo.addr := by simp [v,Store.put]
  have b : saved v = saved s := by funext i;exact Function.update_of_ne (apart _ _) ..
  have ne : v.reg (port 0) ≠ v.reg (slot (arg 9)) := by rw [pos,← reg_saved,b,zero];simp
  have other : v.reg (port 0) ≠ v.reg (slot (arg 3)) := by
    rw [pos,← reg_saved,b,cur];exact fun h => diff (Word.ptr.inj h.symm)
  have one := rRead_runs s (slot (arg 3)) 7 (port 0) cur lk
  have step : (pushBandJob.toRoutine (port 27)).Runs u t 9 s.size := by
    have ptr : u.reg (slot (arg 3)) = .ptr j.addr := (congrFun bank _).trans cur
    have old : u.reg (slot (cell 25)) = saved s (cell 25) := congrFun bank _
    have read : u.heap.lookup j.addr = some (j.raw w) := lk
    have row : Function.update (Function.update (j.raw w) 6 (.ptr j.addr)) 9 (saved s (cell 25)) =
        j.packed w (saved s (cell 25)) := by funext i;fin_cases i <;> rfl
    have link : j.raw w 1 = w := rfl
    apply (Step.sound _ _ ?_).1
    simp +decide [pushBandJob,Step.seqList,Step.exec,ptr,read,link,Store.put,
      slots_ne (by decide : (cell 25).val ≠ (arg 3).val),old,row,t]
    rfl
  have read := rRead_runs v (slot (arg 3)) 8 (port 1) ((congrFun b _).trans cur)
    (show v.heap.lookup j.addr = some (j.raw w) from lk)
  have test : u.reg (port 1) = u.reg (slot (arg 9)) := by
    rw [← reg_saved,bank,zero];simp [u,Store.put]
  have job : classifyJob.Runs v t 12 s.size := by
    exact (Routine.seq_runs (port 27) read (ifEq_true (Q:=halfJob) test step)).mono le_rfl
      (by change max s.size (max s.size s.size) ≤ _;omega)
  have go := Routine.seq_runs (port 27) one
    (ifEq_false (P:=regularBody) ne (ifEq_false (P:=discardCuts) other job))
  refine ⟨t,go.mono le_rfl (by change max s.size (max s.size (max s.size s.size)) ≤ _;omega),
    rfl,?_,Function.update_self ..,?_⟩
  · exact (Function.update_of_ne (slots_ne (by decide : (arg 3).val ≠ (cell 25).val)) ..).trans
      (Function.update_self ..)
  intro i a b
  simp only [reg_saved,t,Store.put,Function.update_of_ne (slots_ne (fun e => b (Fin.ext e))),
    Function.update_of_ne (slots_ne (fun e => a (Fin.ext e))),Function.update_of_ne (apart _ _)]
  exact congrFun bank _

def bracketL (d : BoundRec) := optPtr (d.line.map fun e => e.a.addr)
def bracketR (d : BoundRec) := optPtr (d.line.map fun e => e.b.addr)

def BandJob.load (j : BandJob) (s : State) (next : Word) :=
  let u := s.put (slot (arg 9)) (.ptr j.addr)
  let v := ((u.put (slot (arg 0)) (.ptr j.lo.addr)).put (slot (arg 1)) (.ptr j.hi.addr)).put
    (slot (arg 2)) (bracketL j.lo)
  ((((v.put (slot (arg 3)) (bracketR j.hi)).put (slot (arg 4)) (s.reg (port 1))).put
    (slot (arg 7)) (.ptr j.addr)).put (slot (arg 8)) next).put (slot (arg 9)) .nil

private theorem read_next {u t : State} {i j : Fin R_tp} {n : ℕ} {k : Fin 10}
    {row : TieBookWrapper.Row} {step : Step R_tp 10} {v : Word}
    (ptr : u.reg i = .ptr n) (lk : u.heap.lookup n = some row) (val : row k = v)
    (more : step.exec (u.put j v) = some t) :
    (Step.seq (.read i k j) step).exec u = some t := by
  simp [Step.exec,ptr,lk,val,more]

private theorem again (s : State) (i : Fin R_tp) (a b : Word) :
    (s.put i a).put i b = s.put i b := by simp [Store.put]

theorem take_band (cur : s.reg (port 0) = .ptr j.addr)
    (lk : s.heap.lookup j.addr = some (j.packed w next)) {a b : Line}
    (lo : s.heap.lookup j.lo.addr = some (boundRow j.lo))
    (hi : s.heap.lookup j.hi.addr = some (boundRow j.hi))
    (left : j.lo.line = some a) (right : j.hi.line = some b)
    (la : s.heap.lookup a.addr = some (lineRow a)) (lb : s.heap.lookup b.addr = some (lineRow b))
    (ca : Shadow.Cache s.heap a.a) (cb : Shadow.Cache s.heap b.b) :
    let u := s.put (slot (arg 9)) (.ptr j.addr)
    (takeBand.toRoutine (port 27)).Runs u (j.load s next) 23 s.size := by
  intro u
  apply (Step.sound _ _ ?_).1
  have l : boundRow j.lo .nil 2 = .ptr a.addr := by simp [boundRow,left,optPtr]
  have r : boundRow j.hi .nil 2 = .ptr b.addr := by simp [boundRow,right,optPtr]
  refine read_next (n:=j.addr) (by simp [u,Store.put,Fusion.separate,cur]) lk
    (show j.packed w next 2 = .ptr j.lo.addr from rfl) ?_
  refine read_next (n:=j.addr) (by simp [u,Store.put,Fusion.separate,cur]) lk
    (show j.packed w next 3 = .ptr j.hi.addr from rfl) ?_
  refine read_next (by simp [Store.put,slots_ne (by decide : (arg 0).val ≠ (arg 1).val)]) lo l ?_
  refine read_next (by simp [Store.put,slots_ne (by decide : (arg 1).val ≠ (arg 2).val)]) hi r ?_
  have diff := slots_ne (by decide : (arg 2).val ≠ (arg 3).val)
  refine read_next (by simp [Store.put,diff]) la (show lineRow a 0 = .ptr a.a.cache from rfl) ?_
  refine read_next (by simp [Store.put,diff.symm]) lb (show lineRow b 1 = .ptr b.b.cache from rfl) ?_
  refine read_next (by simp [Store.put,diff]) ca (show cached a.a 6 = bracketL j.lo by
    rw [bracketL,left];rfl) ?_
  refine read_next (by simp [Store.put,diff.symm]) cb (show cached b.b 6 = bracketR j.hi by
    rw [bracketR,right];rfl) ?_
  have commute (s : State) (a b : Word) :
      (s.put (slot (arg 3)) a).put (slot (arg 2)) b =
      (s.put (slot (arg 2)) b).put (slot (arg 3)) a := by
    simp only [Store.put,Function.update_comm diff]
  rw [commute,again,again,commute,again,again]
  simp +decide [Step.seqList,Step.exec,u,Store.put,cur,lk,BandJob.load]
  rfl

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
