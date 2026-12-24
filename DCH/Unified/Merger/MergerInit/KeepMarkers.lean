module

public import DCH.Unified.Merger.MergerInit.Peek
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

def markerRow (c : Packed.Cell) (w : Word) : Row := Function.update (Packed.row c .nil) 9 w

inductive Segment (g : Rows 10) : Word → List Packed.Cell → Word → Prop
  | nil (w) : Segment g w [] w
  | cons {i w c cs z} (lk : g.lookup i = some (markerRow c w)) (tail : Segment g w cs z) :
      Segment g (.ptr i) (c::cs) z

theorem Segment.mono {g h w z} (a : Segment g w xs z) (inc : HeapSub g h) : Segment h w xs z := by
  induction a with
  | nil => exact .nil _
  | cons lk _ ih => exact .cons (inc _ _ lk) ih

theorem Segment.append {g w z r ys} (a : Segment g w xs z) (b : Segment g z ys r) :
    Segment g w (xs ++ ys) r := by
  induction a with
  | nil => exact b
  | cons lk _ ih => exact .cons lk (ih b)

def save : Op := .seqList [
  .read 0 0 9,.read 0 1 10,.read 0 3 11,.read 0 4 12,.read 0 5 13,.read 0 6 14,.read 0 7 15,
  .read 0 2 0,.alloc 7,.write 7 0 9,.write 7 1 10,.write 7 3 11,.write 7 4 12,.write 7 5 13,
  .write 7 6 14,.write 7 7 15,.write 7 9 25,.copy 7 25]

theorem save_runs {c : Packed.Cell} (a : Good f s) (b : Reads f (s.reg 0) (c::xs)) :
    ∃ t, Run f (save.toRoutine 8) s t 35 1 ∧ Top s t ∧
      Segment t.g (t.reg 25) [c] (s.reg 25) ∧ Reads f (t.reg 0) xs := by
  obtain ⟨i,w,p,l,tail⟩ := fetch b
  let j := fresh s f
  let r := markerRow c (s.reg 25)
  let v := ((((s.put 9 (.scalar c.kind)).put 10 (.scalar c.a.pt.1)).put 11 (.scalar c.a.pt.2)).put 12 (.scalar c.a.tag.code)).put 13 (.scalar c.b.pt.1)
  let u := ((v.put 14 (.scalar c.b.pt.2)).put 15 (.scalar c.b.tag.code)).put 0 w
  let t : S := ⟨((u.put 7 (.ptr j)).put 25 (.ptr j)).reg,
    s.g.insert j r⟩
  have lk : (s.g ∪ f).lookup i = _ := a.read _ _ l
  have ev : save.exec (s.mem f) = some (t.mem f) := by
    simp +decide [save,Step.seqList,Step.exec,S.mem,t,u,v,S.put,Store.put,p,lk,j,fresh,Packed.row,r,markerRow]
    exact rows_insert_union (newF s f)
  have top : Top s t := by
    intro k m n
    have e : k ≠ 0 ∧ k ≠ 7 ∧ k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
      repeat' first | constructor | (intro e;subst k;revert m;decide)
    simp [t,u,v,S.put,e,n]
  have h : t.reg 25 = .ptr j := by simp +decide [t,S.put]
  have safe : ∀ k, Valid s.g (r k) := by
    have z : Valid s.g (s.reg 25) := a.head (a:=9) (b:=9) (by decide)
    intro k;fin_cases k <;> simp [r,markerRow,Packed.row,Valid];exact z
  have good : Good f t := a.push (a:=9) (b:=9) (v:=r) (by decide) (new s f)
    (by simp [r,markerRow];rfl) safe rfl (auxHeads top h) (by simp +decide [t,u,v,S.put])
  refine ⟨t,⟨(Step.sound _ _ ev).1,good,Selection.grow (newG s f)⟩,top,?_,?_⟩
  · rw [h];exact .cons (Finmap.lookup_insert _) (.nil _)
  simpa +decide [t,u,S.put] using tail

def marked (I : Inputs) (d : Bool) := (selected I d).reverse.flatMap marker
def bandStream (I : Inputs) (d : Bool) := (initialBands I d).flatMap Packed.band

theorem marked_high (I : Inputs) (d : Bool) : ∀ c ∈ marked I d, 8 ≤ c.kind := by
  have col (k : ℕ) (e : 4 ≤ k) (x : SymX) : ∀ c ∈ Packed.column k x, 8 ≤ c.kind := by
    cases x <;> simp [Packed.column] <;> omega
  intro c hc
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp hc
  simp only [marker,List.mem_append] at h
  rcases h with (h|h)|h
  · exact col 4 (by decide) _ c h
  · exact col 5 (by decide) _ c h
  exact col 6 (by decide) _ c h

theorem bands_low (bs : List Band) (k : ℕ) (l : 2 ≤ k) :
    high k (bs.flatMap Packed.band) = false := by
  cases bs with
  | nil => rfl
  | cons b => cases e : b.lo <;> simp [Packed.band,e,Packed.column,high] <;> omega

def markers := repeatWhileNeq 7 8 8 (seq (save.toRoutine 8) ((look 8).toRoutine 8))

theorem markers_runs {ys : List Packed.Cell} (a : Good f s) (b : Reads f (s.reg 0) (xs ++ ys))
    (flag : Flag s 8 (xs ++ ys)) (big : ∀ c ∈ xs, 8 ≤ c.kind) (small : high 8 ys = false) :
    ∃ t, Run f markers s t (47*xs.length+1) xs.length ∧ Top s t ∧
      Segment t.g (t.reg 25) xs.reverse (s.reg 25) ∧ Reads f (t.reg 0) ys := by
  induction xs generalizing s with
  | nil =>
    have eq : s.reg 7 = .nil := (not_ne_iff.mp (flag.not.mpr (by simpa using small))).trans a.nil
    exact ⟨s,a.stop eq,fun _ _ _ => rfl,.nil _,b⟩
  | cons c cs ih =>
    obtain ⟨v,one,x,g,tail⟩ := save_runs a b
    obtain ⟨u,two,y,_,e,z,_,h⟩ := look_runs one.ok 8 tail
    obtain ⟨t,last,k,m,r⟩ := ih two.ok (by rw [e];exact tail) z
      (fun i mem => big i (.tail _ mem))
    have ne := flag.mpr (by simp [high,big c List.mem_cons_self])
    refine ⟨t,((one.then two).more last ne).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),(x.trans y).trans k,?_,r⟩
    rw [List.reverse_cons]
    exact m.append (by rw [h];exact g.mono (two.then last).inc)

end Native
end DCH.Unified.Merger.MergerInit
