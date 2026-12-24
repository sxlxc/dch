module

public import DCH.Unified.Merger.MergerInit.Chains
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

theorem marked_size (I : Inputs) (d : Bool) :
    (marked I d).length ≤ 24*(1+I.left.length+I.right.length) := by
  have col (k : ℕ) (x : SymX) : (Packed.column k x).length ≤ 2 := by
    cases x <;> simp [Packed.column]
  have aux (ms : List Marker) : (ms.flatMap marker).length ≤ 6*ms.length := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
      simp only [List.flatMap_cons,marker,List.length_append,List.length_cons]
      have := col 4 m.origin;have := col 5 m.left;have := col 6 m.right;omega
  have len : (Ray.stream I d).length ≤ 4*(1+I.left.length+I.right.length) := by
    apply (Sweep.length_markers ..).trans
    cases d <;> simp [source,east,west,wrap] <;> omega
  apply (aux _).trans
  rw [List.length_reverse,selected];have := (greedy_sub none (Ray.stream I d)).length_le;omega

def Selections (g : Rows 10) (I : Inputs) (d : Bool) :=
  ∃ w z, Segment g w (marked I d).reverse z

theorem Selections.mono {g h I d} (a : Selections g I d) (inc : HeapSub g h) : Selections h I d := by
  obtain ⟨w,z,b⟩ := a;exact ⟨w,z,b.mono inc⟩

theorem start (ok : Good f s) (i : R) :
    ∃ t, Run f (rCopy i 0) s t 1 0 ∧ Top s t ∧ t.reg 0 = s.reg i := by
  exact ⟨s.put 0 (s.reg i),⟨rCopy_runs _ _ _,ok.put _ _ (by decide) (by decide),fun _ _ => id⟩,
    fun j l _ => Function.update_of_ne (by intro e;subst j;revert l;decide) _ _,by simp [S.put]⟩

def readBands (i : R) (a : Fin 10) : Code :=
  seq (rCopy i 0) (seq ((look 8).toRoutine 8) (seq markers (bands a)))

theorem port_ne {a : Fin 10} (m : (a,2) ∈ Init.fields) : port a ≠ 25 := by
  simp [Init.fields] at m;rcases m with rfl|rfl|rfl|rfl <;> decide

theorem readBands_runs {I : Inputs} {d : Bool} (ok : Good f s) (i : R) (a : Fin 10)
    (m : (a,2) ∈ Init.fields) (r : Reads f (s.reg i) (bandCells I d)) (nil : hdr s a = .nil) :
    let n := 1+I.left.length+I.right.length
    ∃ t, Run f (readBands i a) s t (5600*n) (200*n) ∧ Others a s t ∧
      Records t.g (hdr t a) (initialBands I d) ∧ Selections t.g I d := by
  obtain ⟨v,cp,k,e⟩ := start ok i
  have rd : Reads f (v.reg 0) (marked I d ++ bandStream I d) := by rw [e];exact r
  obtain ⟨u,go,q,_,z,flag,_,_⟩ := look_runs cp.ok 8 rd
  obtain ⟨w,run,h,seg,tail⟩ := markers_runs go.ok (by rw [z];exact rd) flag (marked_high I d)
    (bands_low _ _ (by decide))
  have fixed := (k.trans q).trans h
  have no : hdr w a = .nil := (fixed _ (by simp [port]) (port_ne m)).trans nil
  obtain ⟨t,last,j,rows⟩ := bands_runs (acc:=[]) run.ok a m (initialBands I d) tail
    (by rw [no];exact .nil)
  have := marked_size I d
  have := (lengths I d).2
  exact ⟨_,(cp.then (go.then (run.then last))).mono (by omega) (by omega),
    (fixed.other _).trans j,rows,_,_,seg.mono last.inc⟩

def readCuts (i : R) (a : Fin 10) := seq (rCopy i 0) (cutLoop a)

theorem readCuts_runs {I : Inputs} {d : Bool} (ok : Good f s) (i : R) (a : Fin 10)
    (m : (a,2) ∈ Init.fields) (r : Reads f (s.reg i) (cutCells I d)) (nil : hdr s a = .nil) :
    let n := 1+I.left.length+I.right.length
    ∃ t, Run f (readCuts i a) s t (1011*n) (48*n) ∧ Others a s t ∧
      CutRows t.g (hdr t a) (cuts I d) := by
  obtain ⟨v,cp,k,e⟩ := start ok i
  have no : hdr v a = .nil := (k _ (by simp [port]) (port_ne m)).trans nil
  obtain ⟨t,go,q,rows⟩ := cuts_runs (acc:=[]) cp.ok a m (cuts I d).reverse
    (by simpa [e,cutCells] using r) (by rw [no];exact ⟨[],rfl,trivial⟩)
  have := (lengths I d).1.trans (lengths I d).2
  refine ⟨_,(cp.then go).mono ?_ ?_,(k.other _).trans q,by simpa using rows⟩
  all_goals rw [List.length_reverse];omega

end Native
end DCH.Unified.Merger.MergerInit
