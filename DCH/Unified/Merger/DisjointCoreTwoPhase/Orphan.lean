module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackStreak
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete Cleanup
open scoped Classical

def orphanHeap (j : BandJob) (cut : BoundRec) (w : Word) :=
  descriptor j.lo .nil ∪ descriptor cut .nil ∪ single j.addr (j.leftHalf cut w)

structure Orphan (j : BandJob) (cut : BoundRec) (w : Word) : Prop where
  lo : isolated j.lo .nil
  hi : isolated cut .nil
  sep : (descriptor j.lo .nil).Disjoint (descriptor cut .nil)
  off : (descriptor j.lo .nil ∪ descriptor cut .nil).Disjoint (single j.addr (j.leftHalf cut w))

variable {s : State} {f : Heap} {j : BandJob} {cut : BoundRec} {w : Word}

theorem Orphan.run (a : Orphan j cut w) (cur : saved s (arg 3) = .ptr j.addr)
    (zero : saved s (arg 9) = .nil) (part : Split s.heap (orphanHeap j cut w) f) :
    ∃ t, packBody.Runs s t 384 s.size ∧ t.heap = f ∧ saved t (arg 3) = w ∧
      ∀ i, i ≠ arg 3 → saved t i = saved s i := by
  have owns : retired.owns (.ptr j.addr) (orphanHeap j cut w) := by
    refine Chain.cons (r:=j.leftHalf cut w) (b:=∅) ?_ Chain.nil Finmap.notMem_empty a.off
    exact ⟨_,_,rfl,a.sep,descriptor_owns a.lo,_,∅,Finmap.union_empty.symm,
      rows_disjoint_comm (TieBookWrapper.emptySep _),descriptor_owns a.hi,rfl⟩
  have cap : retired.rate * (1+(orphanHeap j cut w).keys.card) ≤ 372 := by
    rw [show retired.rate = 62 from rfl,orphanHeap,rows_union_card a.off,rows_union_card a.sep]
    have := (descriptor_size a.lo).2
    have := (descriptor_size a.hi).2
    simp only [single,keys_insert_eq,Finmap.keys_empty,insert_empty_eq,Finset.card_singleton]
    omega
  have lk : s.heap.lookup j.addr = some (j.leftHalf cut w) :=
    part.read (TieBookWrapper.rightRead a.off (Finmap.lookup_insert _))
  have diff : j.addr ≠ j.lo.addr := by
    intro e
    apply a.off j.addr
    · rw [e];simp [descriptor,single]
    simp [single]
  let u := taggedState s (.ptr j.lo.addr) (.ptr j.lo.addr)
  let v := u.put (port 0) (saved u (arg 3))
  let y := v.put (slot (arg 3)) w
  have bank : saved v = saved s := by
    funext i
    exact (Function.update_of_ne (apart i 0) ..).trans (congrFun (taggedState_saved ..) i)
  have ptr : v.reg (port 0) = .ptr j.addr := by
    simp only [v,Store.put,Function.update_self,u,taggedState_saved,cur]
  have p : y.reg (port 0) = .ptr j.addr :=
    (Function.update_of_ne (apart (arg 3) 0).symm w v.reg).trans ptr
  obtain ⟨t,run,hp,_,keep⟩ := routine_runs (s:=y) part (by rw [p];exact owns)
  have read := rRead_runs v (port 0) 1 (slot (arg 3)) ptr (show v.heap.lookup j.addr = _ from lk)
  have go : dropLeft.Runs u t 376 s.size := (Routine.seq_runs (port 27)
    (rCopy_runs u (slot (arg 3)) (port 0)) (Routine.seq_runs (port 27) read run)).mono
      (by omega) (by change max s.size (max s.size s.size) ≤ _;omega)
  refine ⟨t,half_branch (x:=j.lo.addr) (y:=j.lo.addr) cur zero lk rfl rfl diff
    (by rw [ite_eq_left rfl];exact go),hp,by rw [keep];exact Function.update_self ..,?_⟩
  intro i d
  rw [keep,← bank]
  exact Function.update_of_ne (slots_ne (fun e => d (Fin.ext e))) ..

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
