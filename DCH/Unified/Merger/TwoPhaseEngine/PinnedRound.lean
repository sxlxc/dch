module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


namespace Second.Pinned
open Fusion CertRefine DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

variable {S T : Finset Point} {D : Finset Shortcut} {tab : CandidateTable T}
    {x : Data} {side : Bool} {τ : Params} {f g h : Heap} {w : Word}
    {blocks : List (HeldSegment S D tab)} {s : State} {j : BandJob} {block : HeldSegment S D tab}

open Candidate
variable {next : Word}

theorem band_round (cur : s.reg (port 0) = .ptr j.addr)
    (hp : s.heap = f.insert j.addr (j.packed w next)) (fresh : j.addr ∉ f)
    (data : Ready j f x side τ block) :
    ∃ t z k, (round side).Runs s t k (s.size+2*z.inner.length+3) ∧
      t.reg (port 0) = next ∧ t.reg (port 1) = .ptr z.addr ∧ saved t (arg 9) = .nil ∧
      t.heap = (z.storage ∪ f).insert z.addr (siteRow z .nil .nil (bracketL j.lo) (bracketR j.hi) (s.reg (port 1))) ∧
      z.storage.Disjoint f ∧ z.addr ∉ z.storage ∪ f ∧ j.addr ∉ t.heap ∧
      z = Candidate.header (!side) z.addr j.lo j.hi z.inner z.handle z.splitterPhi z.storage ∧
      Preserved s t ∧ CandidateModels side τ block z ∧ z.inner.Sublist (x.lane (!side)) ∧
         k + siteReserve z ≤ (treeRate+17)*(1+z.inner.length) + 56 := by
  have lk : s.heap.lookup j.addr = some (j.packed w next) := by rw [hp];exact Finmap.lookup_insert _
  let u := j.load s next
  have inc : Seed.Contains f u.heap := by
    change Seed.Contains f s.heap;rw [hp];exact Divide.include_insert fresh _
  have fields : saved u (arg 0) = .ptr j.lo.addr ∧ saved u (arg 1) = .ptr j.hi.addr ∧
      saved u (arg 2) = (bracketL j.lo) ∧ saved u (arg 3) = (bracketR j.hi) ∧ saved u (arg 4) = s.reg (port 1) ∧
      saved u (arg 7) = .ptr j.addr ∧ saved u (arg 8) = next ∧ saved u (arg 9) = .nil := by
    simp (disch := apply slots_ne;decide) only [u,BandJob.load,reg_saved,Store.put,
      Function.update_of_ne,Function.update_self,and_self]
  obtain ⟨l,r,a,b,work,key,more,zero⟩ := fields
  obtain ⟨v,z,k,build,ptr,bank,heap,sep,off,shape,geom,subset,cost⟩ := Pinned.fromBounds_runs
    (data.mono inc) l r
  have head : j.addr ∈ u.heap := Finmap.mem_of_lookup_eq_some lk
  have mem : j.addr ∈ v.heap := by rw [heap];simp [head]
  have del := rFree_runs v (slot (arg 7)) ((congrFun bank _).trans key) mem
  let q : State := ⟨v.reg,v.heap.erase j.addr⟩
  have last := rCopy_runs q (slot (arg 8)) (port 0)
  have read := rRead_runs s (port 0) 6 (slot (arg 9)) cur lk
  obtain ⟨_,_,e,le,_⟩ := data.left
  obtain ⟨_,_,d,ld,_⟩ := data.right
  obtain ⟨re,me⟩ := data.west e le
  obtain ⟨rd,md⟩ := data.east d ld
  have test := Pinned.take_band cur lk (inc _ _ data.lr) (inc _ _ data.rr) le ld
    (inc _ _ re) (inc _ _ rd) (backlink_mono me inc)
    (backlink_mono md inc)
  have eq : (s.put (slot (arg 9)) (.ptr j.addr)).reg (port 0) =
      (s.put (slot (arg 9)) (.ptr j.addr)).reg (slot (arg 9)) := by simp [Store.put,cur,Fusion.separate]
  have go := Routine.seq_runs (port 27) read (ifEq_true (Q:=joinRound side) eq
    (Routine.seq_runs (port 27) test (Routine.seq_runs (port 27) build (Routine.seq_runs (port 27) del last))))
  have out : z.storage.Disjoint f := fun i m h => sep i m (by
    change i ∈ s.heap;rw [hp];exact Finmap.mem_insert.mpr (.inr h))
  have diff : z.addr ≠ j.addr := fun e => off (Finmap.mem_union.mpr (.inr (e.symm ▸ head)))
  have tag : j.addr ∉ z.storage := fun m => sep _ m head
  have temp : u.heap = f.insert j.addr (j.packed w next) := hp
  rw [temp] at heap off
  have row : workRow z u = siteRow z .nil .nil (bracketL j.lo) (bracketR j.hi) (s.reg (port 1)) := by
    rw [workRow,a,b,work]
  have sp : z.storage.Disjoint (f.insert j.addr (j.packed w next)) := temp ▸ sep
  have sz : u.size = s.size := rfl
  have peak := build.output_size
  have sz' : q.size ≤ v.size := del.output_size
  have start : (s.put (slot (arg 9)) (j.packed w next 6)).size = s.size := rfl
  refine ⟨_,z,_,go.mono le_rfl (by omega),?_,?_,?_,?_,out,?_,?_,shape,?_,geom,subset,by omega⟩
  · rw [Store.put];simp only [Function.update_self];exact (congrFun bank _).trans more
  · simp only [Store.put,Function.update_of_ne (ports (by decide : (1 : Fin 32) ≠ 0))]; exact ptr
  · simp only [reg_saved,Store.put,Function.update_of_ne (apart _ _)];exact (congrFun bank _).trans zero
  · change v.heap.erase j.addr = _
    rw [heap,row,rows_union_comm sp,← Finmap.insert_union,rows_union_comm (rows_disjoint_comm out),
      Finmap.insert_insert_of_ne _ (Ne.symm diff),rows_erase_insert_of_notMem]
    simp [Ne.symm diff,tag,fresh]
  · simp only [Finmap.mem_union,Finmap.mem_insert,not_or] at off ⊢
    exact ⟨off.1,off.2.2⟩
  · exact fun m => (Finmap.mem_erase.mp m).1 rfl
  intro i hi
  have keep : saved u i = saved s i := by
    have large := hi.1
    simp (disch := apply slots_ne; simp only [arg,Fin.val_castLE];omega) only
      [u,BandJob.load,reg_saved,Store.put,Function.update_of_ne]
  simp only [reg_saved,Store.put,Function.update_of_ne (apart _ _)]
  exact (congrFun bank _).trans keep

end Second.Pinned
end DCH.Unified.Merger.TwoPhaseEngine
