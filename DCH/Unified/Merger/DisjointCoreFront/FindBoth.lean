module
public import DCH.Unified.Merger.DisjointCoreFront.Find
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.Guard
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open InitLane (Wide)
open FingerTree24Mut (Step)
open scoped Classical

def start : Step 35 10 := .seqList [.read 0 3 2,.read 0 1 3,.read 2 6 4,.read 3 6 6,
    .read 0 5 22,.copy 0 16,.copy 9 26,.clear 8]

def findBoth : Routine 35 10 := .seq 8 (start.toRoutine 8)
  (.seq 8 ((look false routes).toRoutine 8)
    (.seq 8 (rCopy 0 27) (.seq 8 ((look true routes).toRoutine 8) (rCopy 0 28))))

def Recorded (x : Data) (b : Bool) (j : ℕ) (v : Loc) (d : Bool) (w : Word) :=
  found x v d w ∨ (w = .nil ∧ ∀ i, x.jump b i d ≠ some j)

variable {x : Data} {r j : ℕ} {h f : Heap} {lo hi : Loc} {b : Bool} {a : Anchors}
  {s : Wide} {I : Inputs} {H : Finset Point} {u : Point → ℕ}

theorem findBoth_runs (g : Graph x r h) (l : Logical x I H u) (full : x.Anchored)
    (part : Split s.heap h f)
    (rd : Readable h a) (cur : s.reg 0 = .ptr a.pivot.addr) (n : Neighbors x b a lo hi)
    (idx : (x.lane b)[j]? = some a.pivot) :
    ∃ t, findBoth.Runs s t 1791 s.size ∧ t.heap = s.heap ∧ t.reg 1 = s.reg 1 ∧
      t.reg 16 = s.reg 0 ∧ t.reg 26 = s.reg 9 ∧
      Recorded x b j a.pivot false (t.reg 27) ∧ Recorded x b j a.pivot true (t.reg 28) := by
  have span := n.span
  obtain ⟨pre,post,e⟩ := span
  obtain ⟨_,lv,iv,_⟩ := links_at g (b:=b) (v:=lo) (by simp [e])
  obtain ⟨_,lw,iw,_⟩ := links_at g (b:=b) (v:=hi) (by simp [e])
  let w := (((s.put 2 (.ptr lo.addr)).put 3 (.ptr hi.addr)).put 4 (optPtr lo.incident)).put 6
    (optPtr hi.incident)
  let z := (((w.put 22 (.ptr a.pivot.node)).put 16 (s.reg 0)).put 26 (s.reg 9)).put 8 .nil
  have ev : start.exec s = some z := by
    simp +decide [start,Step.seqList,Step.exec,cur,part.read rd.loc,Anchors.row,locRow,n.lo,n.hi,
      part.read lv,part.read lw,iv,iw,Store.put,z,w]
  have first : (start.toRoutine 8).Runs s z 15 s.size := (Step.sound _ _ ev).1
  obtain ⟨y,one,keep,west⟩ := find_runs (s:=z) g l full part rfl rfl rfl rfl idx n.span false
  let v := y.put 27 (y.reg 0)
  have fixed (i : Fin 35) (a : i ≠ 0) (b : i ≠ 5) (c : i ≠ 15) (d : i ≠ 27) :
      v.reg i = z.reg i := (Function.update_of_ne d ..).trans (keep.reg _ a b c)
  have sp : Split v.heap h f := by change Split y.heap _ _;rw [keep.heap];exact part
  obtain ⟨q,two,save,east⟩ := find_runs (s:=v) g l full sp
    (fixed 8 (by decide) (by decide) (by decide) (by decide))
    (fixed 22 (by decide) (by decide) (by decide) (by decide))
    (fixed 4 (by decide) (by decide) (by decide) (by decide))
    (fixed 6 (by decide) (by decide) (by decide) (by decide)) idx n.span true
  have go := Routine.seq_runs 8 first (Routine.seq_runs 8 one (Routine.seq_runs 8
    (rCopy_runs y 0 27) (Routine.seq_runs 8 two (rCopy_runs q 0 28))))
  have ys : y.size ≤ s.size := one.output_size
  have qs : q.size ≤ y.size := two.output_size
  refine ⟨_,go.mono le_rfl ?_,save.heap.trans keep.heap,?_,?_,?_,?_,east⟩
  · change max s.size (max s.size (max y.size (max y.size q.size))) ≤ _
    omega
  · exact (save.reg 1 (by decide) (by decide) (by decide)).trans
      (fixed 1 (by decide) (by decide) (by decide) (by decide))
  · exact (save.reg 16 (by decide) (by decide) (by decide)).trans
      (fixed 16 (by decide) (by decide) (by decide) (by decide))
  · exact (save.reg 26 (by decide) (by decide) (by decide)).trans
      (fixed 26 (by decide) (by decide) (by decide) (by decide))
  change Recorded x b j a.pivot false (q.reg 27)
  rw [save.reg 27 (by decide) (by decide) (by decide)]
  exact west

end DCH.Unified.Merger.DisjointCoreFront.Guard
