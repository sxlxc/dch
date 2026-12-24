module
public import DCH.Unified.Merger.DisjointCore.BuildCuts
public import DCH.Unified.Merger.TieBookWrapper.Frames
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TieBookWrapper (Mem Micro Split)
open FingerTree24Mut (Step)

def cacheLink (h : Heap) (v : Loc) :=
  ∃ r, h.lookup v.addr = some r ∧ r 2 = .ptr v.cache

/-- Inputs 0, 1 and 2 are locators. The line borrows its endpoint caches.
The new descriptor owns only the line. -/
def makeBound (k : Kind) : Micro := .seqList [.read 0 2 3,.read 1 2 4,.read 2 2 5,
  .const k.code 6,.alloc 7,.write 7 0 4,.write 7 1 5,.alloc 8,
  .write 8 0 6,.write 8 1 3,.write 8 2 7,.write 8 4 0,.copy 8 0]

def single (a : ℕ) (r : Row) := (∅ : Heap).insert a r

theorem leaf_owns {r : Row} (i : ℕ) (stop : r 9 = .nil) : leaf.owns (.ptr i) (single i r) := by
  have key : (single i r).keys = [i].toFinset := by simp [single,keys_insert_eq]
  exact plain_owns key (by simp) ⟨rfl,_,Finmap.lookup_insert _,stop⟩

theorem single_disjoint {a : ℕ} {r : Row} {g : Heap} (fr : a ∉ g) : (single a r).Disjoint g :=
  fun _ m n => fr (((Finmap.mem_insert.mp m).resolve_right Finmap.notMem_empty) ▸ n)

theorem makeBound_runs (k : Kind) {s : Mem} {v a b : Loc}
    (p : s.reg 0 = .ptr v.addr) (q : s.reg 1 = .ptr a.addr) (z : s.reg 2 = .ptr b.addr)
    (pv : cacheLink s.heap v) (pa : cacheLink s.heap a) (pb : cacheLink s.heap b) :
    ∃ (t : Mem) (i j : ℕ) (g : Heap), let l : Line := ⟨i,a,b,none,none,none⟩
      let d : BoundRec := ⟨j,k,v,some l⟩
      ((makeBound k).toRoutine 9).Runs s t 25 (s.size+2) ∧
      Split t.heap g s.heap ∧ g.keys = {i,j} ∧ i ≠ j ∧
      g.lookup i = some (lineRow l) ∧ g.lookup j = some (boundRow d) ∧
      t.reg 0 = .ptr j ∧ bounds.owns (t.reg 0) g ∧ t.reg 9 = s.reg 9 := by
  obtain ⟨rv,lv,hv⟩ := pv
  obtain ⟨ra,la,ha⟩ := pa
  obtain ⟨rb,lb,hb⟩ := pb
  let i := s.heap.keys.sup Nat.succ
  let l : Line := ⟨i,a,b,none,none,none⟩
  let j := (s.heap.insert i (lineRow l)).keys.sup Nat.succ
  let d : BoundRec := ⟨j,k,v,some l⟩
  let u := (((s.put 3 (.ptr v.cache)).put 4 (.ptr a.cache)).put 5 (.ptr b.cache)).put 6 (.scalar k.code)
  let t : Mem := ⟨(((u.put 7 (.ptr i)).put 8 (.ptr j)).put 0 (.ptr j)).reg,
    (s.heap.insert i (lineRow l)).insert j (boundRow d)⟩
  have ev : (makeBound k).exec s = some t := by
    have e : Function.update (Function.update (fun _ : Fin 10 => Word.nil)
        0 (.ptr a.cache)) 1 (.ptr b.cache) = lineRow l := by
      funext f;fin_cases f <;> rfl
    simp +decide [makeBound,Step.seqList,Step.exec,Store.put,p,q,z,lv,la,lb,hv,ha,hb,e,t,u,i,j]
    congr 1
    funext f
    fin_cases f <;> rfl
  have fr : i ∉ s.heap := fresh_notMem_heap _
  have fresh : j ∉ s.heap.insert i (lineRow l) := fresh_notMem_heap _
  obtain ⟨ne,nj⟩ := not_or.mp (mt Finmap.mem_insert.mpr fresh)
  change j ≠ i at ne
  let g := single i (lineRow l) ∪ single j (boundRow d)
  have sep : (single i (lineRow l)).Disjoint (single j (boundRow d)) :=
    single_disjoint (fun m => (Finmap.mem_insert.mp m).elim ne.symm Finmap.notMem_empty)
  have split : Split t.heap g s.heap := by
    refine ⟨?_,rows_disjoint_union_left.mpr ⟨single_disjoint fr,single_disjoint nj⟩⟩
    change (s.heap.insert i (lineRow l)).insert j (boundRow d) = _ ∪ _
    unfold g single
    rw [Finmap.union_assoc,← Finmap.insert_union,Finmap.empty_union,← Finmap.insert_union,
      Finmap.empty_union,Finmap.insert_insert_of_ne _ ne.symm]
  have cur : t.reg 0 = .ptr j := by simp [t,Store.put]
  refine ⟨t,i,j,g,(Step.sound _ _ ev).1,split,?_,ne.symm,leftRead (Finmap.lookup_insert _),
    rightRead sep (Finmap.lookup_insert _),cur,?_,by simp +decide [t,u,Store.put]⟩
  · simp [g,single,Finmap.keys_union,keys_insert_eq]
  rw [cur]
  refine Chain.cons (a:=single i (lineRow l)) (b:=∅) (r:=boundRow d)
    ?_ Chain.nil Finmap.notMem_empty sep
  exact ⟨_,∅,Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _),
    leaf_owns (r:=lineRow l) i rfl,rfl⟩

end DCH.Unified.Merger.DisjointCore
