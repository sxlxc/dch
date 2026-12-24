module

public import DCH.Unified.Merger.SiteWorklist.Exchange
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Harvest
open Fusion

variable {s : State} {base g f h : Rows 10} {x : Site} {xs ys : List Site}
    {bs : List Span} {i : ℕ}

def endpoint (w tag : Word) := if tag = .nil then w else Word.nil

def encode (x : Site) (a b : Row) : Span :=
  ⟨endpoint x.cell.leftBound (a 0),endpoint x.cell.rightBound (b 0),.nil⟩

def collect : Micro := .seqList [
  .read 35 0 6,.read 35 1 1,.read 35 2 2,.read 1 0 3,.read 2 0 4,
  .ifEq 3 33 (.copy 1 1) (.clear 1),.ifEq 4 33 (.copy 2 2) (.clear 2),
  .free 35,.copy 6 35,.alloc 7,.write 7 0 32,.write 7 1 1,.write 7 2 2,.copy 7 32]

def pack (s : State) (f : Rows 10) (x : Site) (a b : Row) : State :=
  let p := Word.ptr (f.keys.sup Nat.succ)
  let z := ((((s.put 6 x.cell.nextSite).put 1 x.cell.leftBound).put 2 x.cell.rightBound).put 3 (a 0)).put 4 (b 0)
  let u := ((((z.put 1 (encode x a b).left).put 2 (encode x a b).right).put 35 x.cell.nextSite).put 7 p).put 32 p
  ⟨u.reg,f.insert (f.keys.sup Nat.succ) ((encode x a b).row (s.reg 32))⟩

structure Ends (base : Rows 10) (x : Site) (a b : Row) : Prop where
  l : ∃ i, x.cell.leftBound = .ptr i ∧ base.lookup i = some a
  r : ∃ i, x.cell.rightBound = .ptr i ∧ base.lookup i = some b

theorem collect_runs {a b : Row} (ends : Ends f x a b) (cur : s.reg 35 = .ptr i)
    (nil : s.reg 33 = .nil) (heap : s.heap = f.insert i x.cell.row) (fresh : i ∉ f) :
    (collect.toRoutine 33).Runs s (pack s f x a b) collect.cost (s.size+1) := by
  obtain ⟨⟨p,l,lk⟩,⟨q,r,rk⟩⟩ := ends
  have pl : p ≠ i := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
  have qr : q ≠ i := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some rk)
  have row : Function.update (Function.update (Function.update (fun _ : Fin 10 => Word.nil)
       0 (s.reg 32)) 1 (encode x a b).left) 2 (encode x a b).right =
      (encode x a b).row (s.reg 32) := by
    funext j;fin_cases j <;> simp [Span.row,encode]
  have ev : collect.exec s = some (pack s f x a b) := by
    unfold pack
    rw [←row]
    by_cases left : a 0 = .nil <;> by_cases right : b 0 = .nil <;>
      simp +decide [collect,Step.seqList,Step.exec,Store.put,heap,cur,nil,SiteRow.row,
        l,r,Finmap.lookup_insert_of_ne _ pl,Finmap.lookup_insert_of_ne _ qr,lk,rk,
        left,right,erase fresh,encode,endpoint]
    all_goals
      funext j
      by_cases j1 : j = 1 <;> by_cases j2 : j = 2 <;>
        simp +decide [Function.update_apply,j1,j2]

  exact (Step.sound _ _ ev).1

end Harvest

end DCH.Unified.Merger.SiteWorklist
