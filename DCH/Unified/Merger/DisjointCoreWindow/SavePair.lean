module
public import DCH.Unified.Merger.DisjointCoreWindow.Tape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open PerturbCmp

structure TapeArgs (lo v hi : Loc) (s : Wide) : Prop where
  nil : s.reg 5 = .nil
  pivot : s.reg 16 = .ptr v.node
  west : s.reg 17 = .ptr lo.node
  east : s.reg 18 = .ptr hi.node

def setDir (d : Bool) : Step 35 10 := if d then .const 1 14 else .clear 14
def prepareArc (j : Fin 6) (d : Bool) : Step 35 10 := .seqList [
  .read (ownerPort j) (if d then 3 else 2) 12,
  .read (ownerPort j) (if d then 1 else 0) 13,
  .ifEq 12 13 (setDir (!d)) (setDir d),
  .ifEq 13 16 (.copy (if d then 17 else 18) 13) .skip]

def saveArc (j : Fin 6) (d : Bool) : Step 35 10 := .seq (prepareArc j d) pushArc
def savePair (j : Fin 6) : Step 35 10 := .seq (saveArc j false) (saveArc j true)

variable {s t : Wide} {base : Heap} {cs : List Arc} {lo v hi : Loc} {o : OwnerRec}
  {j : Fin 6} {z : ℕ} {p : Params}

theorem TapeKeep.port (k : TapeKeep s t) (i : Fin 6) :
    t.reg (ownerPort i) = s.reg (ownerPort i) :=
  k _ (.inl (by simp only [ownerPort];omega))

theorem TapeArgs.move (a : TapeArgs lo v hi s) (k : TapeKeep s t) : TapeArgs lo v hi t :=
  ⟨(k 5 (by decide)).trans a.nil,(k 16 (by decide)).trans a.pivot,
   (k 17 (by decide)).trans a.west,(k 18 (by decide)).trans a.east⟩

theorem prepareArc_exec (args : TapeArgs lo v hi s) (ptr : s.reg (ownerPort j) = .ptr o.addr)
    (lk : s.heap.lookup o.addr = some (ownerRow o z)) (d : Bool) :
    ∃ t, (prepareArc j d).exec s = some t ∧ TapeKeep s t ∧ t.heap = s.heap ∧
      t.reg 19 = s.reg 19 ∧ t.reg 12 = .ptr (o.src d).node ∧
      t.reg 13 = .ptr (redirect lo v hi o d).node ∧ t.reg 14 = direction (forward o d) := by
  let a := (s.put 12 (.ptr (o.src d).node)).put 13 (.ptr (o.dst d).node)
  let b := a.put 14 (direction (forward o d))
  let u := b.put 13 (.ptr (redirect lo v hi o d).node)
  have ne : ownerPort j ≠ 12 := by simp [ownerPort,Fin.ext_iff];omega
  have ev : (prepareArc j d).exec s = some u := by
    have x : (ownerRow o z) (if d then 3 else 2) = .ptr (o.src d).node := by cases d <;> rfl
    have y : (ownerRow o z) (if d then 1 else 0) = .ptr (o.dst d).node := by cases d <;> rfl
    simp +decide [prepareArc,Step.seqList,Step.exec,ptr,ne,lk,x,y,Store.put]
    by_cases h : (o.src d).node = (o.dst d).node <;>
      by_cases e : (o.dst d).node = v.node <;> cases d <;>
      simp +decide [h,e,u,b,a,forward,redirect,Step.exec,Store.put,direction,setDir,
        args.pivot,args.east,args.west,Function.update_comm (show (13 : Fin 35) ≠ 14 by decide)]
    all_goals split_ifs <;> simp +decide [args.pivot,args.east,args.west]
  refine ⟨u,ev,?_,rfl,rfl,rfl,rfl,rfl⟩
  intro i m
  simp [u,b,a,Store.put,show i ≠ 12 by omega,show i ≠ 13 by omega,show i ≠ 14 by omega]

theorem saveArc_exec (args : TapeArgs lo v hi s) (ptr : s.reg (ownerPort j) = .ptr o.addr)
    (lk : base.lookup o.addr = some (ownerRow o z)) (st : TapeState base s cs)
    (d : Bool) (order : Ordered p lo v hi o d) :
    ∃ t, (saveArc j d).exec s = some t ∧ TapeKeep s t ∧
      TapeState base t (nontrivialArc (command p lo v hi o d) ++ cs) := by
  obtain ⟨w,first,save,hp,hd,src,dst,flag⟩ := prepareArc_exec args ptr (st.contains lk) d
  obtain ⟨t,run,keep,out⟩ := pushArc_exec (a:=command p lo v hi o d)
    (st.move hp hd) src dst flag order
  exact ⟨t,by rw [saveArc,Step.exec,first];exact run,save.trans keep,out⟩

def pairCommands (p : Params) (lo v hi : Loc) (o : OwnerRec) :=
  nontrivialArc (command p lo v hi o true) ++ nontrivialArc (command p lo v hi o false)

theorem savePair_exec (args : TapeArgs lo v hi s) (ptr : s.reg (ownerPort j) = .ptr o.addr)
    (lk : base.lookup o.addr = some (ownerRow o z)) (st : TapeState base s cs)
    (order : ∀ d, Ordered p lo v hi o d) :
    ∃ t, (savePair j).exec s = some t ∧ TapeKeep s t ∧
      TapeState base t (pairCommands p lo v hi o ++ cs) := by
  obtain ⟨w,first,save,mid⟩ := saveArc_exec args ptr lk st false (order false)
  obtain ⟨t,second,keep,out⟩ := saveArc_exec (args.move save) ((save.port j).trans ptr)
    lk mid true (order true)
  exact ⟨t,by rw [savePair,Step.exec,first];exact second,save.trans keep,
    by rw [pairCommands,List.append_assoc];exact out⟩

end DCH.Unified.Merger.DisjointCoreWindow
