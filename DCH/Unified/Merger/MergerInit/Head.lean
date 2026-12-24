module

public import DCH.Unified.Merger.MergerInit.EntryLoop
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

def Others (a : Fin 10) (s t : S) :=
  ∀ i : R, 16 ≤ i.val → i ≠ 25 → i ≠ port a → t.reg i = s.reg i
theorem Others.trans {a} (x : Others a s t) (y : Others a t u) : Others a s u :=
  fun i l n e => (y i l n e).trans (x i l n e)
theorem Top.other (a : Fin 10) (x : Top s t) : Others a s t := fun i l n _ => x i l n
def link (a : Fin 10) (x y z : R) : Op := .seqList [.alloc 9,.write 9 0 x,.write 9 1 y,
  .write 9 2 (port a),.write 9 3 z,.copy 9 (port a)]

theorem link_runs (ok : Good f s) (a : Fin 10) (m : (a,2) ∈ Init.fields)
    (x y z : R) (ne : x ≠ 9 ∧ y ≠ 9 ∧ z ≠ 9)
    (u : Valid s.g (s.reg x)) (v : Valid s.g (s.reg y)) (w : Valid s.g (s.reg z)) :
    ∃ t, Run f ((link a x y z).toRoutine 8) s t 11 1 ∧ Others a s t ∧
      t.reg 0 = s.reg 0 ∧ ∃ i r, hdr t a = .ptr i ∧ t.g.lookup i = some r ∧
        r 0 = s.reg x ∧ r 1 = s.reg y ∧ r 2 = hdr s a ∧ r 3 = s.reg z := by
  let i := fresh s f
  let r := Selection.bandRow (s.reg x) (s.reg y) (hdr s a) (s.reg z)
  let t : S := ⟨((s.put 9 (.ptr i)).put (port a) (.ptr i)).reg,s.g.insert i r⟩
  have high (j : Fin 10) : port j ≠ 9 := by simp [port,Fin.ext_iff];omega
  have ev : (link a x y z).exec (s.mem f) = some (t.mem f) := by
    simp +decide [link,Step.seqList,Step.exec,t,S.mem,S.put,Store.put,i,fresh,r,
      Selection.bandRow,directoryRow,hdr,ne,high]
    exact rows_insert_union (newF s f)
  have safe : ∀ j, Valid s.g (r j) := by
    have h := ok.head m
    intro j;fin_cases j <;> simp [r,Selection.bandRow,directoryRow,Valid] <;> assumption
  have head : hdr t = Function.update (hdr s) a (.ptr i) := by
    funext j;by_cases e : j = a
    · subst j;simp [t,hdr,S.put]
    have p : port j ≠ port a := by simpa [port,Fin.ext_iff] using e
    simp [t,hdr,S.put,p,high,e]
  have low (j : R) (l : j.val ≤ 8) : t.reg j = s.reg j := by
    have n : j ≠ port a := by intro e;subst j;simp [port] at l;omega
    have k : j ≠ 9 := by intro e;subst j;revert l;decide
    simp [t,S.put,n,k]
  have good := ok.push (v:=r) m (new s f) (by simp [r,Selection.bandRow,directoryRow])
    (t:=t) safe rfl head (low _ (by decide))
  refine ⟨t,⟨(Step.sound _ _ ev).1,good,Selection.grow (newG s f)⟩,?_,low _ (by decide),i,r,
    by rw [head,Function.update_self],Finmap.lookup_insert _,?_,?_,?_,?_⟩
  · intro j l _ n
    have h : j ≠ 9 := by intro e;subst j;revert l;decide
    simp [t,S.put,n,h]
  all_goals simp [r,Selection.bandRow,directoryRow]

def pushBand (a : Fin 10) := seq (twoCols 0 1)
  (seq (rCopy 14 2) (seq entries ((link a 1 2 3).toRoutine 8)))
def bands (a : Fin 10) := repeatWhileNeq 0 8 8 (pushBand a)

theorem band_runs {bs : List Band} (ok : Good f s) (a : Fin 10) (m : (a,2) ∈ Init.fields)
    (b : Band) (read : Reads f (s.reg 0) (Packed.band b ++ xs)) (low : high 4 xs = false)
    (prev : Records s.g (hdr s a) bs) :
    ∃ t, Run f (pushBand a) s t (272*b.exits.length+273) (11*b.exits.length+11) ∧
      Others a s t ∧ Records t.g (hdr t a) (bs ++ [b]) ∧ Reads f (t.reg 0) xs := by
  rw [Packed.band,List.append_assoc] at read
  obtain ⟨v,go,k,_,x,y,rest⟩ := twoCols_runs ok 0 1 (by decide) (by decide) b.lo b.hi read
  let u := v.put 2 (v.reg 14)
  have cp : Run f (rCopy 14 2) v u 1 0 := ⟨rCopy_runs _ _ _,go.ok.put _ _
    (by decide) (by decide),fun _ _ => id⟩
  have top : Top v u := fun i l _ => Function.update_of_ne (by intro e;subst i;revert l;decide) _ _
  obtain ⟨w,run,p,d,e,it,tail⟩ := entries_runs cp.ok b.exits (by simpa +decide [u,S.put] using rest) low
  have left : Gaps.column w.g (w.reg 1) b.lo := by
    rw [d,show u.reg 1 = v.reg 1 by simp +decide [u,S.put]];exact Selection.col_mono x (cp.then run).inc
  have right : Gaps.column w.g (w.reg 2) b.hi := by
    rw [e,show u.reg 2 = v.reg 14 by simp [u,S.put]];exact Selection.col_mono y (cp.then run).inc
  obtain ⟨t,last,h,head,i,r,ptr,lk,l,g,q,j⟩ := link_runs run.ok a m 1 2 3 (by decide)
    (colValid left) (colValid right) (entValid it)
  have all := go.then (cp.then (run.then last))
  have same := (k.trans top).trans p
  refine ⟨t,all.mono (by omega) (by omega),(same.other _).trans h,?_,by rw [head];exact tail⟩
  obtain ⟨i₁,h₁,c₁⟩ := Selection.col_mono left last.inc
  obtain ⟨i₂,h₂,c₂⟩ := Selection.col_mono right last.inc
  have ne : port a ≠ 25 := by simp [Init.fields] at m;rcases m with rfl|rfl|rfl|rfl <;> decide
  rw [ptr]
  exact .snoc lk (l.trans h₁) (g.trans h₂) c₁ c₂ (by rw [j];exact it.mono last.inc)
    (by rw [q,hdr,same _ (by simp [port]) ne];exact prev.mono all.inc)

end Native
end DCH.Unified.Merger.MergerInit
