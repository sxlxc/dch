module

public import DCH.Unified.Merger.MergerInit.ReadSide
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

structure Data (I : Inputs) (h : Row) (g : Rows 10) : Prop where
  blocks : Blocks h Init.fields g
  safe : ∀ i r, g.lookup i = some r → ∀ j, Valid g (r j)
  west : Records g (h 3) (initialBands I false)
  westCuts : CutRows g (h 5) (cuts I false)
  east : Records g (h 6) (initialBands I true)
  eastCuts : CutRows g (h 8) (cuts I true)
  empty : h 4 = .nil ∧ h 7 = .nil
  selected : ∀ d, Selections g I d
  size : g.keys.card ≤ 496*(1+I.left.length+I.right.length)

theorem Data.congr {I h g} (d : Data I h g) {r : Row}
    (e : ∀ i : Fin 10, 3 ≤ i.val → r i = h i) : Data I r g := by
  refine ⟨d.blocks.congr ?_,d.safe,?_,?_,?_,?_,?_,d.selected,d.size⟩
  · intro z m
    exact (e _ (by simp [Init.fields] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).symm
  · rw [e 3 (by decide)];exact d.west
  · rw [e 5 (by decide)];exact d.westCuts
  · rw [e 6 (by decide)];exact d.east
  · rw [e 8 (by decide)];exact d.eastCuts
  rw [e 4 (by decide),e 7 (by decide)];exact d.empty

theorem Data.set {I h g} (d : Data I h g) (old : Row) : Data I (Init.set old h) g :=
  d.congr (by intro i l;fin_cases i <;> simp [Init.set] at l ⊢)

def beginGraph : Op := .seqList [.clear 8,.clear 19,.clear 20,.clear 21,.clear 22,.clear 23,.clear 24,.clear 25]

private theorem blank {h : Row} (n : ∀ i : Fin 10, 3 ≤ i.val → h i = .nil) : Blocks h Init.fields ∅ := by
  have push (i f : Fin 10) (ls : List Slot) (p : 3 ≤ i.val) (b : Blocks h ls ∅) :
      Blocks h ((i,f)::ls) ∅ := by
    have z := Blocks.cons (a:=(∅ : Rows 10)) (ads:=[]) (f:=f) (i:=i)
      (fun _ m _ => Finmap.notMem_empty m) (by simp) (by simp) (n i p) b
    simpa using z
  repeat' first | apply push | exact Blocks.nil | decide

theorem begin_runs (s : Store 32 10) :
    ∃ t, (beginGraph.toRoutine 8).Runs s (t.mem s.heap) 15 s.size ∧ Good s.heap t ∧
      (∀ i : R, 26 ≤ i.val → t.reg i = s.reg i) ∧
      (∀ i : Fin 10, 3 ≤ i.val → hdr t i = .nil) := by
  let v := (((s.put 8 .nil).put 19 .nil).put 20 .nil).put 21 .nil
  let t : S := ⟨((((v.put 22 .nil).put 23 .nil).put 24 .nil).put 25 .nil).reg,∅⟩
  have n : ∀ i : Fin 10, 3 ≤ i.val → hdr t i = .nil := by
    intro i l;fin_cases i <;> simp +decide [hdr,port,t,v,Store.put] at l ⊢
  have ev : beginGraph.exec s = some (t.mem s.heap) := by
    simp [beginGraph,Step.seqList,Step.exec,S.mem,t,v,Store.put]
  refine ⟨t,(Step.sound _ _ ev).1,⟨fun _ m _ => Finmap.notMem_empty m,blank n,
    by simp [t],by simp +decide [t,v,Store.put]⟩,?_,n⟩
  intro i l
  have ne : i ≠ 8 ∧ i ≠ 19 ∧ i ≠ 20 ∧ i ≠ 21 ∧ i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 25 := by
    repeat' first | constructor | (intro e;subst i;revert l;decide)
  simp [t,v,Store.put,ne]

def graph := seq (beginGraph.toRoutine 8) (seq (readBands 26 3)
  (seq (readCuts 27 5) (seq (readBands 28 6) (readCuts 29 8))))

theorem graph_runs {I : Inputs} (s : Store 32 10)
    (b : Reads s.heap (s.reg 26) (bandCells I false)) (c : Reads s.heap (s.reg 27) (cutCells I false))
    (d : Reads s.heap (s.reg 28) (bandCells I true)) (e : Reads s.heap (s.reg 29) (cutCells I true)) :
    let n := 1+I.left.length+I.right.length
    ∃ t, graph.Runs s (t.mem s.heap) (13242*n) (s.size+496*n) ∧
      t.g.Disjoint s.heap ∧ Data I (hdr t) t.g := by
  obtain ⟨v,start,ok,k,nil⟩ := begin_runs s
  obtain ⟨u,one,l,x,m⟩ := readBands_runs (I:=I) (d:=false) ok 26 3 (by decide)
    (by rw [k 26 (by decide)];exact b) (nil 3 (by decide))
  obtain ⟨w,two,h,y⟩ := readCuts_runs (I:=I) (d:=false) one.ok 27 5 (by decide)
    (by rw [l _ (by decide) (by decide) (by decide),k _ (by decide)];exact c)
    (by rw [hdr,l _ (by decide) (by decide) (by decide)];exact nil 5 (by decide))
  obtain ⟨z,three,j,p,n⟩ := readBands_runs (I:=I) (d:=true) two.ok 28 6 (by decide)
    (by rw [h _ (by decide) (by decide) (by decide),l _ (by decide) (by decide) (by decide),
            k _ (by decide)];exact d)
    (by rw [hdr,h _ (by decide) (by decide) (by decide),l _ (by decide) (by decide) (by decide)]
        exact nil 6 (by decide))
  obtain ⟨t,four,o,q⟩ := readCuts_runs (I:=I) (d:=true) three.ok 29 8 (by decide)
    (by rw [j _ (by decide) (by decide) (by decide),h _ (by decide) (by decide) (by decide),
            l _ (by decide) (by decide) (by decide),k _ (by decide)];exact e)
    (by rw [hdr,j _ (by decide) (by decide) (by decide),h _ (by decide) (by decide) (by decide),
            l _ (by decide) (by decide) (by decide)]
        exact nil 8 (by decide))
  have a := three.then four
  have r := two.then a
  have all := Routine.seq_runs 8 start (one.then r).go
  have sz := start.output_size
  have go : graph.Runs s (t.mem s.heap) (13242*(1+I.left.length+I.right.length))
      (s.size+496*(1+I.left.length+I.right.length)) := all.mono (by omega) (by omega)
  refine ⟨_,go,four.ok.sep,four.ok.layout,four.ok.safe,?_,?_,?_,q,?_,?_,?_⟩
  · rw [hdr,o _ (by decide) (by decide) (by decide),j _ (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide)];exact x.mono r.inc
  · rw [hdr,o _ (by decide) (by decide) (by decide),j _ (by decide) (by decide) (by decide)]
    exact y.mono a.inc
  · rw [hdr,o _ (by decide) (by decide) (by decide)];exact p.mono four.inc
  · constructor <;> rw [hdr,o _ (by decide) (by decide) (by decide),j _ (by decide) (by decide) (by decide),
      h _ (by decide) (by decide) (by decide),l _ (by decide) (by decide) (by decide)]
    · exact nil 4 (by decide)
    exact nil 7 (by decide)
  · intro side;cases side
    · exact m.mono r.inc
    exact n.mono four.inc
  have le := go.output_size
  rw [Store.size,S.mem,rows_union_card four.ok.sep,Store.size] at le
  omega

end Native
end DCH.Unified.Merger.MergerInit
