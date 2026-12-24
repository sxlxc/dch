module

public import DCH.Parametric.SecondaryHeader
import Mathlib.Tactic

/-! Publish all persistent roots after an update. The historical counter
increases on insertion. The extent sidecar, page routing record and the
navigation arena head retain their original values. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.SecondaryHeader
open PointerMachine Merger.Physical.BridgeCode
open Incremental.ResidentBase (Image Stored)
open scoped Classical

def age (erase : Bool) (n : ℕ) := if erase then n else n+1
def delta (erase : Bool) : ℝ := if erase then 0 else 1

def published (row : Fin 6→Word) (v : Image) (n : ℕ) :=
  Function.update (Function.update (Function.update (Function.update row 0 v.root) 1 v.head) 2 v.list) 4 (.scalar n)

theorem published_header (row : Fin 6→Word) (v : Image) (n : ℕ) : Header (published row v n) v n := by
  refine ⟨?_,?_,?_,?_⟩ <;> simp [published]

@[simp] theorem sidecar (row : Fin 6→Word) (v : Image) (n : ℕ) : published row v n 3=row 3 := rfl

@[simp] theorem arenaHead (row : Fin 6→Word) (v : Image) (n : ℕ) : published row v n 5=row 5 := rfl

def publish (erase : Bool) : Code := ops [.read 37 4 36,.assignment (.constant (delta erase) 35),
  .assignment (.arithmetic .add 36 35 36),.write 37 0 0,.write 37 1 26,.write 37 2 30,.write 37 4 36,.assignment (.copy 38 0)]

def updated (s : Mem) (erase : Bool) (a : ℕ) (row : Fin 6→Word) (v : Image) (n : ℕ) : Mem :=
  ⟨(((s.put 35 (.scalar (delta erase))).put 36 (.scalar (age erase n))).put 0 (s.reg 38)).reg,
    s.heap.insert a (published row v (age erase n))⟩

theorem publish_exec (s : Mem) (erase : Bool) (a : ℕ) (row : Fin 6→Word) (v : Image) (n : ℕ)
    (ptr : s.reg 37=.ptr a) (lk : s.heap.lookup a=some row) (count : row 4=.scalar n)
    (root : s.reg 0=v.root) (head : s.reg 26=v.head) (list : s.reg 30=v.list) :
    (publish erase).exec s=some (updated s erase a row v n) := by
  have val : (n : ℝ)+delta erase=(age erase n : ℕ) := by cases erase <;> simp [delta,age]
  simp [publish,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,ptr,lk,count,root,head,list,
    val,updated,published,Function.update_comm (show (36 : Fin 39)≠35 by decide)]

def edit (erase : Bool) : Routine 39 6 := .seq 29 (enter.code 29)
  (.seq 29 ((Incremental.ResidentBase.edit erase).bank 2) ((publish erase).code 29))

theorem edit_runs (s : Mem) {r a v n} (rep : At s.heap r a v n) (erase : Bool) (p : Point)
    (legal : Incremental.ResidentBase.legal erase p v.points) (ptr : s.reg 0=.ptr r)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    ∃ t w k,(edit erase).Runs s t k (s.size+7+6*v.points.card) ∧ At t.heap r a w (age erase n) ∧
      w.points=Incremental.ResidentBase.edited erase p v.points ∧ t.reg 0=.ptr r ∧
      t.heap.keys\names w a=s.heap.keys\names v a ∧ (∀i∈s.heap.keys,i∉names v a → t.heap.lookup i=s.heap.lookup i) ∧
      (∀row,s.heap.lookup a=some row → t.heap.lookup a=some (published row w (age erase n))) ∧
      k+w.credit≤v.credit+Incremental.ResidentBase.editCost erase v.points.card+30 := by
  let m := opened s r a v
  let b := m.base (K:=2)
  obtain ⟨u,w,k,run,model,points,frame,root,head,list,time⟩ := Incremental.ResidentBase.edit_runs (s:=b) v rep.state erase p legal
    (by simp [b,m,opened,Store.base,Store.put]) (by simp [b,m,opened,Store.base,Store.put])
    (by simp [b,m,opened,Store.base,Store.put]) (by simp [b,m,opened,Store.base,Store.put]) x y
  let z := u.extend (m.extra (K:=2))
  have lift := (Incremental.ResidentBase.edit erase).bank_runs (m.extra (K:=2)) run
  rw [Store.extend_base] at lift
  have low (i : Fin 37) : z.reg (Fin.castAdd 2 i)=u.reg i := by simp [z,Store.extend]
  have handle : z.reg 37=.ptr a := (Incremental.NeighborPayload.bank_high (K:=2) m u 37 (by decide)).trans (by simp [m,opened,Store.put])
  have resident : z.reg 38=.ptr r := (Incremental.NeighborPayload.bank_high (K:=2) m u 38 (by decide)).trans (by simp [m,opened,Store.put])
  obtain ⟨row,rd,_,_,_,count⟩ := rep.header
  obtain ⟨page,lk,ports⟩ := rep.ports
  obtain ⟨keepHdr,hdrFree⟩ := frame.kept a (Finmap.mem_of_lookup_eq_some rd) rep.header_external
  obtain ⟨keepPage,pageFree⟩ := frame.kept r (Finmap.mem_of_lookup_eq_some lk) rep.resident_external
  let t := updated z erase a row w n
  have final_ := publish_exec z erase _ _ w n handle (keepHdr.trans rd) count ((low 0).trans root) ((low 26).trans head) ((low 30).trans list)
  have enter_ := (enter.sound 29 (enter_exec rep ptr)).1
  have record := ((publish erase).sound 29 final_).1
  have full := Routine.seq_runs 29 enter_ (Routine.seq_runs 29 lift record)
  have cap : z.size≤s.size+7+6*v.points.card := run.output_size
  have preserved (i) (ne : i≠a) : t.heap.lookup i=u.heap.lookup i := Finmap.lookup_insert_of_ne _ ne
  have js : t.heap.keys=u.heap.keys := by
    ext i;simp [t,updated,z,Store.extend,Finmap.mem_keys]
    intro eq;exact eq ▸ Finmap.mem_of_lookup_eq_some (keepHdr.trans rd)
  have aged : w.points.card≤age erase n := by
    rw [points];cases erase
    · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ rep.count)
    · exact Finset.card_erase_le.trans rep.count
  refine ⟨t,w,30+k,full.mono (by change 12+1+(k+1+16)≤_;omega) (by change max s.size (max (s.size+7+6*v.points.card) z.size)≤_;omega),
    ⟨⟨page,(preserved _ rep.distinct).trans (keepPage.trans lk),ports⟩,⟨_,Finmap.lookup_insert _,published_header ..⟩,
      model.mono (fun i hi => preserved i (fun eq => hdrFree (eq ▸ hi))),rep.distinct,pageFree,hdrFree,aged⟩,points,
    (by simp [t,updated,Store.put,resident]),?_,?_,?_,by omega⟩
  · rw [js]
    ext i
    have h := Finset.ext_iff.mp frame.keys i
    change (i∈u.heap.keys\w.rows ↔ i∈s.heap.keys\v.rows) at h
    simp only [Finset.mem_sdiff,names,Finset.mem_insert] at *;tauto
  · intro i live miss
    have sep : i≠a ∧ i∉v.rows := by simpa [names,not_or] using miss
    exact (preserved i sep.1).trans (frame.kept i live sep.2).1
  · intro value which
    cases Option.some.inj (which.symm.trans rd)
    exact Finmap.lookup_insert _

end DCH.Parametric.SecondaryHeader
