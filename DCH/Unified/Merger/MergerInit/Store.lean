module

public import DCH.Unified.Merger.MergerInit.Archive
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Packed

open Machine

abbrev Item := Word × List Cell
inductive Lists (base : Rows 10) : Rows 10 → List Item → Prop
  | nil : Lists base base []
  | cons {h g w cells xs} (sep : g.Disjoint h) (list : Tape g w cells)
      (rest : Lists base h xs) : Lists base (g ∪ h) ((w,cells)::xs)

variable {f h k : Rows 10} {xs ys : List Item}

theorem Lists.inc (x : Lists f h xs) : HeapSub f h := by
  induction x with
  | nil => exact fun _ _ => id
  | cons d _ _ ih => exact fun _ _ l => under d (ih _ _ l)

theorem Lists.append (a : Lists h k xs) (b : Lists f h ys) : Lists f k (xs ++ ys) := by
  induction a with
  | nil => exact b
  | cons d l _ ih => exact .cons d l ih

theorem Lists.split (x : Lists f h xs) : ∃ g, h = g ∪ f ∧ g.Disjoint f ∧ Lists ∅ g xs := by
  induction x with
  | nil => exact ⟨∅,by simp,fun _ m _ => Finmap.notMem_empty m,.nil⟩
  | @cons h a w k xs sep list _ ih =>
    obtain ⟨g,rfl,d,p⟩ := ih
    rw [rows_disjoint_union_right] at sep
    exact ⟨a ∪ g,(rows_union_assoc ..).symm,rows_disjoint_union_left.mpr ⟨sep.2,d⟩,
      .cons sep.1 list p⟩

theorem Lists.closed (a : Lists ∅ h xs) :
    ∀ i r, h.lookup i = some r → ∀ j k, r j = .ptr k → k ∈ h.keys := by
  generalize e : (∅ : Rows 10) = f at a
  induction a with
  | nil => subst f;simp
  | @cons h g _ _ _ d l _ ih =>
    intro i r lk j k ptr
    rw [Finmap.keys_union,Finset.mem_union]
    by_cases m : i ∈ g
    · rw [Finmap.lookup_union_left m] at lk
      exact .inl (l.safe _ _ lk _ _ ptr)
    rw [Finmap.lookup_union_right m] at lk
    exact .inr (ih _ _ lk _ _ ptr)

theorem Out.list {s : Mem} {cs} (a : Out f s cs) : Lists f s.heap [(s.reg 1,cs)] := by
  obtain ⟨g,eq,d,t⟩ := a.store
  rw [eq];exact .cons d t .nil

abbrev N := 16+width
def cutIn := Fin.castAdd width (0 : R)
def cutOut := Fin.castAdd width (1 : R)
def bandIn := Banks.right 16 width (low 0)
def bandOut := Banks.right 16 width (low 1)
def markerIn := Banks.right 16 width input
def side := Banks.join shortcuts archive (low 0)
def contents (I : Inputs) (d : Bool) (r : Fin N → Word) : List Item :=
  [(r bandOut,bandCells I d),(r cutOut,cutCells I d)]

structure Ports (I : Inputs) (d : Bool) (h : Rows 10) (r : Fin N → Word) : Prop where
  sc : CutRows h (r cutIn) (cuts I d)
  bs : Gaps.Records h (r bandIn) (initialBands I d)
  ms : Selection.Candidates h (r markerIn) (Ray.stream I d)

theorem Ports.mono {I d r} (a : Ports I d f r) (inc : HeapSub f h) : Ports I d h r :=
  ⟨a.sc.mono inc,a.bs.mono inc,candidates_mono a.ms inc⟩

theorem side_runs {s : Store N 10} {I d} (a : Ports I d s.heap s.reg) :
    let n := 1+I.left.length+I.right.length
    ∃ t, side.Runs s t ((4*symCmpXClock+4700)*n) (s.size+104*n) ∧
      Lists s.heap t.heap (contents I d t.reg) := by
  let u := s.base (R:=16) (K:=width)
  let b := s.extra (R:=16) (K:=width)
  obtain ⟨v,go,one⟩ := shortcuts_runs (s:=u) a.sc
  let w : State := ⟨b,v.heap⟩
  obtain ⟨t,run,two⟩ := archive_runs (s:=w) (I:=I) (d:=d)
    (a.bs.mono one.inc) (candidates_mono a.ms one.inc)
  have all := Banks.runs (b:=b) (low 0) go run
  rw [show Banks.store u.reg b u.heap = s from Store.extend_base _] at all
  have len := (lengths I d).1.trans (lengths I d).2
  have su : u.size = s.size := rfl
  have sw : w.size = v.size := rfl
  have sv := go.output_size
  refine ⟨_,all.mono (by rw [Nat.add_mul (4*symCmpXClock),Nat.add_mul (4*symCmpXClock)];omega) (by omega),?_⟩
  simp only [contents,bandOut,cutOut,Banks.right_reg,Banks.left_reg]
  exact two.list.append one.list

end Packed
end DCH.Unified.Merger.MergerInit
