module

public import DCH.Unified.Merger.MergerBands.Project
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Gaps
open SymbolicCreate Overlay Seeding

abbrev Exit := SymX × SymX

structure Band where
  lo : SymX
  hi : SymX
  exits : List Exit

def split (lo hi : SymX) : List Exit → List SymGap
  | [] => [⟨lo,hi⟩]
  | (x,y)::xs => ⟨lo,x⟩ :: ⟨x,y⟩ :: split y hi xs

def Band.gaps (b : Band) := split b.lo b.hi b.exits

/-- The row for each record points back to the preceding one. The
logical order of the records is the order of the selected origins. -/
inductive Entries (h : Rows 10) : Word → List Exit → Word → Prop
  | nil (w) : Entries h w [] w
  | cons {i r l u x y xs w} (lk : h.lookup i = some r)
      (a : r 0 = .ptr l) (b : r 1 = .ptr u)
      (p : SymXRow h l x) (q : SymXRow h u y)
      (rest : Entries h (.ptr i) xs w) : Entries h (r 2) ((x,y)::xs) w

inductive Records (h : Rows 10) : Word → List Band → Prop
  | nil : Records h .nil []
  | snoc {i r l u lo hi xs bs} (lk : h.lookup i = some r)
      (a : r 0 = .ptr l) (b : r 1 = .ptr u)
      (p : SymXRow h l lo) (q : SymXRow h u hi)
      (items : Entries h .nil xs (r 3)) (prev : Records h (r 2) bs) :
      Records h (.ptr i) (bs ++ [⟨lo,hi,xs⟩])

theorem Entries.sweep {h : Rows 10} {first last : Word} {xs : List Exit}
    (rows : Entries h first xs last) (lo hi z : SymX) (acc : List SymGap)
    (prev : ∀ x, Selections h lo first x (acc ++ [⟨z,x⟩])) :
    Selections h lo last hi (acc ++ split z hi xs) := by
  induction rows generalizing z acc with
  | nil => exact prev hi
  | @cons i r l u x y xs w lk a b p q _ ih =>
    have next (k) : Selections h lo (.ptr i) k
        ((acc ++ [⟨z,x⟩,⟨x,y⟩]) ++ [⟨y,k⟩]) := by
      simpa using (Selections.step (hi:=k) lk a b p q (prev x))
    simpa [split] using ih y _ next

theorem Records.sweep {h : Rows 10} {w} {bs : List Band} (rows : Records h w bs) :
    Bands h w (bs.flatMap Band.gaps) := by
  induction rows with
  | nil => exact .nil
  | @snoc i r l u lo hi xs bs lk a b p q items _ ih =>
    rw [List.flatMap_append,List.flatMap_singleton]
    exact .step lk a b p q (items.sweep lo hi lo [] (fun _ => .nil _)) ih

def Band.Matches (t : Params) (V : List Selected) (b : Band) (z : ColumnBand) : Prop :=
  b.lo.evalX t = z.1 ∧ b.hi.evalX t = z.2 ∧
  List.Forall₂ (fun (e : Exit) (v : Selected) =>
    e.1.evalX t = v.left.1 ∧ e.2.evalX t = v.right.1) b.exits (V.filter (inBand z))

theorem split_eval {t : Params} {xs : List Exit} {vs : List Selected}
    (ok : List.Forall₂ (fun e v => e.1.evalX t = v.left.1 ∧ e.2.evalX t = v.right.1) xs vs)
    (a b : SymX) :
    (split a b xs).map (·.eval t) = gapColumns (a.evalX t) (b.evalX t) vs := by
  induction ok generalizing a with
  | nil => rfl
  | @cons x v _ _ eq _ ih =>
    rcases x with ⟨l,r⟩
    simp only [split,List.map_cons,gapColumns,ih]
    rw [← eq.1,← eq.2]
    rfl

theorem eval_records {t : Params} {bs : List Band} {V : List Selected} {zs : List ColumnBand}
    (ok : List.Forall₂ (Band.Matches t V) bs zs) :
    (bs.flatMap Band.gaps).map (·.eval t) =
      zs.flatMap (fun z => gapColumns z.1 z.2 (V.filter (inBand z))) := by
  induction ok with
  | nil => rfl
  | cons eq _ ih =>
    obtain ⟨l,r,exits⟩ := eq
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih,Band.gaps,split_eval exits,l,r]

theorem eval_initial {A B : List Point} (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point))
    (dis : Disjoint A.toFinset B.toFinset) {b : Directional A B legal.1}
    (run : b.Runs) (correct : b.Correct) {t : Params} {bs : List Band}
    (ok : List.Forall₂ (Band.Matches t b.out.selections) bs b.out.bands) :
    (bs.flatMap Band.gaps).map (·.eval t) = columns b.out := by
  obtain ⟨Q,_,sel,_,sorted,_⟩ := initializeSelected_full legal
  have init := run.start
  simp only [initialReal,sel,Option.some.injEq] at init
  have labels : b.out.selections = Q.map Selected.ofCertificate :=
    congrArg Batch.selections init.symm
  rw [eval_records ok,columns]
  symm
  apply selectBands_eq
  · have ha : A = UpperChain A.toFinset := legal.1
    have hb : B = UpperChain B.toFinset := legal.2
    rw [correct.actual,ha,hb]
    exact realBands_order gp dis
  · intro z m
    rw [correct.actual] at m
    obtain ⟨_,_,_,lt,_,rfl⟩ := mem_realBands.mp m
    exact lt.le
  rw [labels]
  exact List.pairwise_map.mpr sorted

end Gaps
end DCH.Unified.Merger.MergerBands
