module
public import DCH.Unified.Merger.Splitter.FullCopy
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

open FingerTree24SplitJoin (Model splitAtRoutine splitAtLogRoutine_runs C_sp)

def cutInit := ops [.micro prepareSplitStep,.micro (.copy 25 9),.micro (.copy 1 8),
  .micro (.ifEq 15 28 (.seq (.clear 24) (.clear 25)) (.read 1 prevField 25)),.ar .sub 15 28 26]
def cutPorts : List (Fin 32) := [8,9,24,25,26,27,28,29,30,31]
def cutEnd : Micro := .seqList [.copy 2 7,.copy 30 2,.copy 31 3]
def cutCode := seq (liftCode cutInit.code) <| seq (protect (splitAtRoutine.bank 4) cutPorts)
  (liftCode (cutEnd.toRoutine 27))

variable {s : Mem} {pre suf : List Item} {m : Item} {p : ℕ} {a f : Rows}

structure CutReady (s : Mem) (pre : List Item) (m : Item) (suf : List Item) : Prop where
  first : s.reg 24 = firstPtr pre
  last : s.reg 25 = lastPtr pre
  count : s.reg 26 = num pre.length
  null : s.reg 27 = .nil
  unit : s.reg 28 = .scalar 1
  flag : s.reg 29 = .scalar 1
  head : s.reg 8 = firstPtr (m::suf)
  tail : s.reg 9 = lastPtr (m::suf)
  key : s.reg 30 = .scalar m.key
  pay : s.reg 31 = m.payload

theorem cut_init (o : OpenTreeRep s (pre ++ m::suf) p a f) (r : pivot s m)
    (ptr : s.reg 1 = .ptr m.addr) (rank : s.reg 15 = num (pre.length+1))
    (flag : s.reg 29 = .scalar 1) :
    ∃ u, cutInit.code.Runs s u 20 s.size ∧ u.heap = s.heap ∧ u.reg 0 = s.reg 0 ∧
      u.reg 1 = .ptr m.addr ∧ CutReady u pre m suf := by
  have back (ne : pre ≠ []) : ∃ row, s.heap.lookup m.addr = some row ∧ row prevField = lastPtr pre := by
    obtain ⟨row,lk,eq,_⟩ := o.links pre.length (by simp)
    have e : ((pre ++ m::suf).map Item.addr)[pre.length]'(by simp) = m.addr := by
      rw [List.getElem_map,List.getElem_append_right le_rfl]
      simp
    rw [e] at lk
    refine ⟨row,lk,?_⟩
    rw [eq,List.map_append,List.getElem?_append_left (by simp;have := List.length_pos_of_ne_nil ne;omega)]
    simp [lastPtr,List.getLast?_eq_getElem?]
  let u := (((((s.put 30 (.scalar m.key)).put 31 m.payload).put 2 (s.reg 24)).put 3
    (s.reg 25)).put 9 (s.reg 25)).put 8 (.ptr m.addr)
  let v := if pre = [] then (u.put 24 .nil).put 25 .nil else u.put 25 (lastPtr pre)
  let t := v.put 26 (num pre.length)
  have ev : cutInit.eval s = some t := by
    by_cases e : pre = []
    · subst pre
      simp +decide [cutInit,ops,Op.eval,prepareSplitStep,Step.seqList,Step.exec,Assignment.eval,
        Arithmetic.eval,Store.put,r.1,r.2,ptr,rank,o.unit,t,v,u,num]
    obtain ⟨row,lk,prev⟩ := back e
    have nz : (pre.length : ℝ) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil e).ne'
    simp +decide [cutInit,ops,Op.eval,prepareSplitStep,Step.seqList,Step.exec,Assignment.eval,
      Arithmetic.eval,Store.put,r.1,r.2,ptr,rank,o.unit,t,v,u,num,e,nz,lk,prev]
  have run : cutInit.code.Runs s t 20 s.size := (Op.sound _ ev).mono (by decide) le_rfl
  refine ⟨t,run,?_⟩
  have tail : s.reg 25 = lastPtr (m::suf) := by rw [o.right,lastPtr,List.getLast?_append];simp [lastPtr,List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil m suf)]
  cases pre <;> simp +decide [t,v,u,Store.put,ptr] <;> constructor <;>
    simp +decide [flag,o.left,tail,o.null,o.unit,firstPtr,lastPtr,optPtr]

theorem shape {w : Word} {xs : List Item} (h : Model w xs p a) : OpenShape w xs p a := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨_,rfl,tree⟩
  · exact .empty
  exact .live tree

theorem cut_end {u v : Mem} {b : Rows} {q : ℕ}
    (ready : CutReady u pre m suf) (hh : v.heap = a ∪ b ∪ f)
    (dab : a.Disjoint b) (df : (a ∪ b).Disjoint f)
    (l : Model (v.reg 0) pre p a) (rr : Model (v.reg 2) (m::suf) q b) :
    let z := overlay cutPorts u v
    ∃ t, (cutEnd.toRoutine 27).Runs z t 5 z.size ∧ Pair t pre (m::suf) p q a b f ∧
      pivot t m ∧ t.reg 29 = .scalar 1 := by
  let z := overlay cutPorts u v
  let t := ((z.put 7 (z.reg 2)).put 2 (z.reg 30)).put 3 (z.reg 31)
  have run : (cutEnd.toRoutine 27).Runs z t 5 z.size :=
    (Step.sound _ _ (by simp +decide [cutEnd,Step.seqList,Step.exec,t,Store.put])).1
  obtain ⟨af,bf⟩ := (Finmap.disjoint_union_left ..).mp df
  rw [Finmap.union_assoc] at hh
  refine ⟨t,run,⟨⟨?_,hh,(Finmap.disjoint_union_right ..).mpr ⟨dab,af⟩,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_⟩,bf⟩,?_,?_⟩
  all_goals simp +decide [t,z,Store.put,overlay,cutPorts,shape l,shape rr,ready.first,ready.last,
    ready.count,num,ready.null,ready.unit,ready.head,ready.tail,pivot,ready.key,ready.pay,ready.flag]

end DCH.Unified.Merger.Splitter.Full
