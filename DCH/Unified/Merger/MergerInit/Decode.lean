module

public import DCH.Unified.Merger.MergerInit.Extract
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Native

open Packed Gaps
variable {s t u : S} {f : Rows 10} {xs : List Packed.Cell}

inductive Reads (f : Rows 10) : Word → List Packed.Cell → Prop
  | nil : Reads f .nil []
  | cons {i w c xs} (lk : f.lookup i = some (Packed.row c w)) (rest : Reads f w xs) :
      Reads f (.ptr i) (c::xs)

theorem readTape {h w} (a : Tape h w xs) (inc : HeapSub h f) : Reads f w xs := by
  induction a with
  | nil => exact .nil
  | cons c new _ ih =>
    exact .cons (inc _ _ (Finmap.lookup_insert _)) (ih (fun _ _ l => inc _ _ (Selection.grow new _ _ l)))

theorem fetch {w c} (a : Reads f w (c::xs)) :
    ∃ i next, w = .ptr i ∧ f.lookup i = some (Packed.row c next) ∧ Reads f next xs := by
  cases a with | cons l b => exact ⟨_,_,rfl,l,b⟩

theorem Good.keep (a : Good f s) (g : t.g = s.g) (k : ∀ i : R, 16 ≤ i.val → t.reg i = s.reg i)
    (nil : t.reg 8 = s.reg 8) : Good f t := by
  have h : hdr t = hdr s := funext fun i => k _ (by simp [port])
  exact ⟨g.symm ▸ a.sep,by rw [h,g];exact a.layout,by rw [g];exact a.safe,nil.trans a.nil⟩

theorem Good.put (a : Good f s) (i : R) (w : Word) (l : i.val < 16) (ne : i ≠ 8) :
    Good f (s.put i w) := a.keep rfl
      (fun j m => Function.update_of_ne (by intro e;subst j;omega) _ _)
      (Function.update_of_ne ne.symm _ _)

def first := (pull 1 3 4).toRoutine 8
def pair := seq first (seq ((pull 5 6 7).toRoutine 8) (rRead 0 2 0))

structure Pair (s t : S) (c : Packed.Cell) : Prop where
  keep : Keep s t
  x : pt t 11 c.a
  y : pt t 10 c.b
  z : t.reg 12 = s.reg 10
  w : t.reg 13 = s.reg 11

theorem pair_runs {c : Packed.Cell} (a : Good f s) (b : Reads f (s.reg 0) (c::xs)) :
    ∃ t, Run f pair s t 49 2 ∧ Pair s t c ∧ Reads f (t.reg 0) xs := by
  obtain ⟨i,w,p,l,tail⟩ := fetch b
  obtain ⟨v,one,x⟩ := pull_runs a p l 1 3 4 c.a (by simp [Packed.row]) (by simp [Packed.row]) (by simp [Packed.row])
  obtain ⟨u,two,y⟩ := pull_runs one.ok (x.zero.trans p) l 5 6 7 c.b
    (by simp [Packed.row]) (by simp [Packed.row]) (by simp [Packed.row])
  let t := u.put 0 (Packed.row c w 2)
  have rd : Run f (rRead 0 2 0) u t 1 0 :=
    ⟨rRead_runs (u.mem f) 0 2 0 (y.zero.trans (x.zero.trans p)) (two.ok.read _ _ l),
      two.ok.put _ _ (by decide) (by decide),fun _ _ => id⟩
  have k : Keep u t := by
    intro j m;have ne : j ≠ 0 := by intro e;subst j;revert m;decide
    simp [t,S.put,ne]
  refine ⟨t,one.then (two.then rd),⟨(x.keep.trans y.keep).trans k,x.point.move two.inc ?_,
    y.point.move rd.inc ?_,?_,?_⟩,?_⟩
  all_goals simp +decide [t,S.put,y.a,y.b,y.c,x.a,x.b,Packed.row,tail]

def colRow (s : S) (full : Bool) : Row :=
  let a := if full then s.reg 13 else s.reg 10
  let r := Function.update (Function.update (fun _ => .nil : Row) 0
    (.scalar (if full then 1 else 0))) 1 a
  let v := if full then Function.update (Function.update (Function.update r 2 (s.reg 12))
    3 (s.reg 11)) 4 (s.reg 10) else r
  Function.update v 9 (s.reg 25)

def mkCol (full : Bool) : Op :=
  if full then .seqList [.const 1 9,.alloc 14,.write 14 0 9,.write 14 1 13,.write 14 2 12,
    .write 14 3 11,.write 14 4 10,.write 14 9 25,.copy 14 25]
  else .seqList [.const 0 9,.alloc 14,.write 14 0 9,.write 14 1 10,.write 14 9 25,.copy 14 25]

def encoded (s : S) (f : Rows 10) (b : Bool) : S :=
  let j := fresh s f
  ⟨(((s.put 9 (.scalar (if b then 1 else 0))).put 14 (.ptr j)).put 25 (.ptr j)).reg,
    s.g.insert j (colRow s b)⟩

theorem mkCol_runs (a : Good f s) (b : Bool) (v : Valid s.g (s.reg 10))
    (m : b = true → Valid s.g (s.reg 11) ∧ Valid s.g (s.reg 12) ∧ Valid s.g (s.reg 13)) :
    let t := encoded s f b
    Run f ((mkCol b).toRoutine 8) s t 17 1 ∧ Keep s t ∧ t.reg 0 = s.reg 0 := by
  let t := encoded s f b
  have ev : (mkCol b).exec (s.mem f) = some (t.mem f) := by
    cases b <;> simp +decide [mkCol,Step.seqList,Step.exec,t,encoded,S.put,Store.put,S.mem,colRow,fresh]
    all_goals exact rows_insert_union (newF s f)
  have k : Keep s t := by
    intro i h
    have ne : i ≠ 9 ∧ i ≠ 14 ∧ i ≠ 25 := by simp [Fin.ext_iff] at h ⊢;omega
    simp [t,encoded,S.put,ne]
  have safe : ∀ j, Valid s.g (colRow s b j) := by
    have z : Valid s.g (s.reg 25) := a.head (a:=9) (b:=9) (by decide)
    intro j;cases b
    · fin_cases j <;> simp [colRow,Valid] <;> assumption
    obtain ⟨l,h,r⟩ := m rfl
    fin_cases j <;> simp [colRow,Valid] <;> assumption
  have ok : Good f t := a.push (a:=9) (b:=9) (v:=colRow s b) (by decide) (new s f)
    (by simp [colRow];rfl) safe rfl
    (auxHeads (fun i l h => k i (.inr ⟨l,h⟩)) (by simp [t,encoded,S.put])) (k _ (by decide))
  refine ⟨⟨(Step.sound _ _ ev).1.mono ?_ ?_,ok,Selection.grow (newG s f)⟩,k,by simp +decide [encoded,S.put]⟩
  · cases b <;> decide
  cases b <;> exact le_rfl

end Native
end DCH.Unified.Merger.MergerInit
