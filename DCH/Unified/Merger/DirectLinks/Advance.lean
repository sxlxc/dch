module

public import DCH.Unified.Merger.DirectLinks.Merge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Merge

variable {a b : Site} {xs ys : List Site} {h f : Rows 10} {s : State}

def Stay (s t : State) := ∀ i : Fin regs, i.val < 10 ∨ 16 ≤ i.val → t.reg i = s.reg i

inductive Advance (h : Rows 10) (a b : Site) (xs ys : List Site) :
    Rows 10 → List Site → List Site → Prop
  | left (lt : a.point.1 < b.point.1) : Advance h a b xs ys h xs (b::ys)
  | right (lt : b.point.1 < a.point.1) : Advance h a b xs ys h (a::xs) ys
  | both {r v} (eq : a.point.1 = b.point.1)
      (l : h.lookup a.addr = some r) (m : h.lookup b.addr = some v)
      (x : r 4 = .nil) (y : v 4 = .nil) :
      Advance h a b xs ys (patch h a b r v) xs ys

theorem advance (heap : s.heap = h ∪ f) (x : Input h (a::xs)) (y : Input h (b::ys))
    (ne : a.addr ≠ b.addr) (left : s.reg 10 = .ptr a.addr)
    (right : s.reg 11 = .ptr b.addr) (nil : s.reg 8 = .nil) :
    ∃ t g us vs, (step.toRoutine 8).Runs s t 30 s.size ∧ t.heap = g ∪ f ∧
      Advance h a b xs ys g us vs ∧ t.reg 10 = front us ∧ t.reg 11 = front vs ∧ Stay s t := by
  obtain ⟨⟨r,u,l,n,c,z,lc,ax,ay⟩,_⟩ := x
  obtain ⟨⟨v,w,m,o,d,k,mc,bx,by'⟩,_⟩ := y
  have inc : Seed.Contains h s.heap := fun _ _ rd => by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let p := (((s.put 12 (.ptr a.cache)).put 13 (.ptr b.cache)).put
    14 (.scalar a.point.1)).put 15 (.scalar b.point.1)
  have save (i : Fin regs) (hi : i.val < 10 ∨ 16 ≤ i.val) :
      i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 15 := by unfold regs at *;omega
  rcases lt_trichotomy a.point.1 b.point.1 with lt|eq|gt
  · let t := p.put 10 (front xs)
    have ev : step.exec s = some t := by
      simp +decide [step,Step.seqList,Step.exec,t,p,Store.put,left,right,nil,inc _ _ l,
        inc _ _ m,c,d,inc _ _ lc,inc _ _ mc,ax,bx,lt,n]
    refine ⟨t,h,_,_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,heap,.left lt,
      rfl,by simp +decide [t,p,Store.put,right,front],?_⟩
    intro i hi
    obtain ⟨i1,_,i3,i4,i5,i6⟩ := save i hi
    simp [t,p,Store.put,i1,i3,i4,i5,i6]
  · let q := (p.put 14 (.scalar a.point.2)).put 15 (.scalar b.point.2)
    let t : State := ⟨((q.put 10 (front xs)).put 11 (front ys)).reg,patch s.heap a b r v⟩
    have ev : step.exec s = some t := by
      by_cases e : a.point.2 = b.point.2 <;>
        simp +decide [step,Step.seqList,Step.exec,t,p,q,Store.put,left,right,nil,inc _ _ l,
          inc _ _ m,c,d,inc _ _ lc,inc _ _ mc,ax,bx,ay,by',eq,e,n,o,ne,ne.symm,patch]
    refine ⟨t,_,_,_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,?_,.both eq l m z k,
      by simp +decide [t,Store.put],rfl,?_⟩
    · change patch s.heap _ _ _ _ = _
      unfold patch;split <;> simp only [heap,Finmap.insert_union]
    intro i hi
    obtain ⟨i1,i2,i3,i4,i5,i6⟩ := save i hi
    simp [t,p,q,Store.put,i1,i2,i3,i4,i5,i6]
  let t := p.put 11 (front ys)
  have ev : step.exec s = some t := by
    simp +decide [step,Step.seqList,Step.exec,t,p,Store.put,left,right,nil,inc _ _ l,
      inc _ _ m,c,d,inc _ _ lc,inc _ _ mc,ax,bx,gt,gt.not_gt,o]
  refine ⟨t,h,_,_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,heap,.right gt,
    by simp +decide [t,p,Store.put,left,front],rfl,?_⟩
  intro i hi
  obtain ⟨_,i2,i3,i4,i5,i6⟩ := save i hi
  simp [t,p,Store.put,i2,i3,i4,i5,i6]

end Merge

end DCH.Unified.Merger.DirectLinks
