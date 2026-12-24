module

public import DCH.Unified.Merger.CertRefine.Color
public import DCH.Unified.Merger.CertRefine.Reclaim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Seed
open PointerMachine HeapFrame DCH.Merger.Physical DCH.Unified.JoinDelete
open FingerTree24Mut (Step Item C_pot_ins optPtr)
open Splitter (OpenTreeRep firstPtr lastPtr values buildInit extendRightRoutine extendCost)
open scoped Classical

def entries (k : Cell → ℕ) (xs : List Cell) := xs.map fun c => (c.point.1,Word.ptr (k c))

def keys (xs : List Cell) := xs.map fun c => c.point.1

def read : Splitter.Micro := .seqList [.read 31 2 3,.read 3 0 2,.read 31 1 31]
def extend : Splitter.Code := .seq 27 (read.toRoutine 27) extendRightRoutine
def loop : Splitter.Code := repeatWhileNeq 31 27 27 extend
def build : Splitter.Code := .seq 27 (buildInit.toRoutine 27) loop

variable {k : Cell → ℕ} {cs : List Cell} {f h : Rows 10} {s : Splitter.Mem} {xs : List Item} {p : ℕ}

def Coordinates (f : Rows 10) (k : Cell → ℕ) (cs : List Cell) :=
  ∀ c ∈ cs, ∃ r, f.lookup (k c) = some r ∧ r 0 = .scalar c.point.1

theorem extend_runs {c : Cell} (a : OpenTreeRep s xs p h f)
    (thread : Release.Thread f k (c::cs)) (coords : Coordinates f k (c::cs))
    (cur : s.reg 31 = .ptr c.addr) (ord : ∀ i ∈ xs, i.key < c.point.1) :
    ∃ t b q g work, extend.Runs s t work (f.keys.card + 2*(xs.length+1) + 1) ∧
      OpenTreeRep t (xs ++ [⟨b,c.point.1,.ptr (k c)⟩]) q g f ∧
      t.reg 31 = head cs ∧ t.reg 30 = s.reg 30 ∧
      work + C_pot_ins*q ≤ C_pot_ins*p + extendCost + 6 := by
  obtain ⟨⟨r,rd,n,v⟩,_⟩ := thread
  obtain ⟨z,l,key⟩ := coords c List.mem_cons_self
  let u := ((s.put 3 (.ptr (k c))).put 2 (.scalar c.point.1)).put 31 (head cs)
  have ev : read.exec s = some u := by
    simp +decide [read,Step.seqList,Step.exec,Store.put,cur,a.heap,under a.disj rd,
      under a.disj l,key,v,n,u]
  have go : (read.toRoutine 27).Runs s u 5 s.size := (Step.sound _ _ ev).1
  have rep : OpenTreeRep u xs p h f := by
    refine ⟨?_,a.heap,a.disj,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [u,Store.put,a.shape,a.left,a.right,a.count,a.null,a.unit]
  obtain ⟨t,b,q,g,w,run,end_,keep,fee⟩ := Splitter.extendRightRoutine_runs rep
    (k:=c.point.1) (v:=.ptr (k c)) (by simp +decide [u,Store.put])
    (by simp +decide [u,Store.put]) ord
  have size := a.size_le
  exact ⟨t,b,q,g,5+1+w,(Routine.seq_runs 27 go run).mono le_rfl (by omega),end_,
    keep.1.trans (by simp [u,Store.put]),keep.2.trans (by simp +decide [u,Store.put]),by omega⟩

theorem loop_runs (a : OpenTreeRep s xs p h f) (thread : Release.Thread f k cs)
    (coords : Coordinates f k cs) (cur : s.reg 31 = head cs)
    (ord : (xs.map Item.key ++ keys cs).Pairwise (· < ·)) :
    ∃ t ys q g work, loop.Runs s t work (f.keys.card + 2*(xs.length+cs.length) + 1) ∧
      OpenTreeRep t ys q g f ∧ values ys = values xs ++ entries k cs ∧
      t.reg 30 = s.reg 30 ∧ work + C_pot_ins*q ≤ C_pot_ins*p + (extendCost+8)*cs.length + 1 := by
  induction cs generalizing s xs p h with
  | nil =>
    have sz := a.size_le
    exact ⟨s,xs,p,h,1,(whileNeq_done (body:=extend) (g:=27)
      (cur.trans a.null.symm)).mono le_rfl (by simp;omega),a,by simp [entries],rfl,by simp;omega⟩
  | cons c cs ih =>
    change s.reg 31 = .ptr c.addr at cur
    have lt : ∀ i ∈ xs, i.key < c.point.1 := by
      rw [List.pairwise_append] at ord
      exact fun i hi => ord.2.2 _ (List.mem_map_of_mem hi) _ (by simp [keys])
    obtain ⟨u,b,q,g,w,go,rep,n,save,cost⟩ := extend_runs a thread coords cur lt
    obtain ⟨t,ys,z,o,m,run,final,eq,e,fee⟩ := ih rep thread.2.2
      (fun i hi => coords i (.tail _ hi)) n (by simpa [keys] using ord)
    have sz := a.size_le
    have us := rep.size_le
    have dif : s.reg 31 ≠ s.reg 27 := by simp [cur,a.null]
    refine ⟨t,ys,z,o,w+2+m,(whileNeq_step dif go run).mono le_rfl ?_,
      final,?_,e.trans save,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_nil] at us ⊢;omega
    · simpa [values,entries] using eq
    rw [List.length_cons,Nat.mul_succ];omega

theorem build_runs (thread : Release.Thread s.heap k cs) (coords : Coordinates s.heap k cs)
    (cur : s.reg 31 = head cs) (ord : (keys cs).Pairwise (· < ·)) :
    ∃ t ys q g work, build.Runs s t work (s.size + 2*cs.length + 1) ∧
      OpenTreeRep t ys q g s.heap ∧ values ys = entries k cs ∧ t.reg 30 = s.reg 30 ∧
      work + C_pot_ins*q ≤ (extendCost+8)*cs.length + 13 := by
  let u := (((((s.put 0 .nil).put 24 .nil).put 25 .nil).put 26 (.scalar 0)).put 27 .nil).put 28 (.scalar 1)
  have ini : (buildInit.toRoutine 27).Runs s u 11 s.size :=
    (Step.sound _ _ (by simp [buildInit,Step.seqList,Step.exec,u])).1
  have a : OpenTreeRep u [] 0 ∅ s.heap := by
    refine ⟨?_,by simp [u,Store.put],fun _ m _ => Finmap.notMem_empty m,?_,?_,?_,?_,?_⟩ <;>
      simp +decide [u,Store.put,firstPtr,lastPtr,optPtr]
    exact .empty
  obtain ⟨t,ys,q,g,w,run,rep,eq,save,cost⟩ := loop_runs a thread coords
    (by simp +decide [u,Store.put,cur]) (by simpa using ord)
  exact ⟨t,ys,q,g,11+1+w,(Routine.seq_runs 27 ini run).mono le_rfl
    (by simp [Store.size];omega),rep,by simpa [values] using eq,
    save.trans (by simp +decide [u,Store.put]),by omega⟩

end DCH.Unified.Merger.CertRefine.Seed
