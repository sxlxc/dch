module

public import DCH.JoinDelete.CheckedOperations
public import DCH.Merger.Machine.Packets
import Mathlib.Tactic

/-! The stable point records of §3.2. The first two fields share the merger's
coordinate convention. A singleton leaf doubles as its one-element shell list.
The base carries the current owner and the head of the merger-locator list.
Flags use the base's own address for true and the null word for false. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical
open PointerMachine FingerTree.Code
open scoped Classical

/-- Addresses belong to a single set in the forest. -/
structure Directory where
  base : Point → ℕ
  leaf : Point → ℕ
  top : Point → Option ℕ

def flag (a : ℕ) (b : Bool) : Word := if b then .ptr a else .nil

def baseRow (p : Point) (a leaf : ℕ) (top : Option ℕ) (live visible : Bool) (f : Fin 9) : Word :=
  match f.val with
  | 0 => .scalar p.1
  | 1 => .scalar p.2
  | 2 => .ptr leaf
  | 3 => flag a (!live)
  | 4 => flag a visible
  | 5 => (top.map Word.ptr).getD .nil
  | _ => .nil

/-- The flags concern the points physically present in this tree, including
hidden tombstones. The handle of a surviving point can be reused by the caller. -/
def Directory.Rep (d : Directory) (h : Storage) (S : Finset Point) (live : Point → Bool) :=
  ∀ p ∈ S, h.lookup (d.base p) = some (baseRow p (d.base p) (d.leaf p) (d.top p)
    (live p) (decide (p ∈ vertexFinset S)))

def makeOps : List Op :=
  [.allocate 2, .allocate 3, .put ⟨3,0,0⟩, .put ⟨3,1,1⟩,
    .put ⟨3,2,2⟩, .put ⟨3,4,3⟩, .put ⟨2,0,3⟩]

/-- Given coordinates in registers 0 and 1, return a singleton root in 2
and a fresh public handle in 3. The root is a valid one-element merger input. -/
theorem makeSet_call (m : Memory) (p : Point) (x : m.regs 0 = .scalar p.1) (y : m.regs 1 = .scalar p.2) :
    ∃ (n : Memory) (leaf base : ℕ), ∃ call : (program makeOps).Call (m.atPC makeOps 0)
      (n.atPC makeOps ⟨makeOps.length, by omega⟩),
      call.time = 7 ∧ call.space ≤ m.heap.keys.card + 2 ∧
      n.regs 2 = .ptr leaf ∧ n.regs 3 = .ptr base ∧
      leaf ∉ m.heap.keys ∧ base ∉ m.heap.keys ∧ leaf ≠ base ∧
      n.heap.keys = insert base (insert leaf m.heap.keys) ∧ Merger.Physical.Extends m.heap n.heap ∧
      (Directory.mk (fun _ => base) (fun _ => leaf) (fun _ => none)).Rep n.heap {p} (fun _ => true) ∧
      Merger.Physical.Chain n.heap 1 [⟨leaf,base,p⟩] := by
  let leaf := m.fresh
  let blank : Fin 9 → Word := fun _ => .nil
  let h := m.heap.insert leaf blank
  let stage : Memory := ⟨Function.update m.regs 2 (.ptr leaf), h⟩
  let base := stage.fresh
  have oldLeaf : leaf ∉ m.heap.keys := m.fresh_absent
  have newBase : base ∉ h.keys := stage.fresh_absent
  have ne : leaf ≠ base := by
    intro eq
    exact newBase (eq ▸ (show leaf ∈ h.keys by simp [h,insertKeys]))
  have oldBase : base ∉ m.heap.keys := fun hb => newBase (by simp [h,insertKeys,hb])
  let row := baseRow p base leaf none true true
  let shell := Function.update blank 0 (.ptr base)
  let reg := Function.update stage.regs 3 (.ptr base)
  let n : Memory := ⟨reg, (h.insert base row).insert leaf shell⟩
  have shape : Function.update (Function.update (Function.update (Function.update blank 0 (.scalar p.1))
      1 (.scalar p.2)) 2 (.ptr leaf)) 4 (.ptr base) = row := by
    funext j
    fin_cases j <;> rfl
  have atLeaf : (h.insert base row).lookup leaf = some blank := by
    simp [h,Finmap.lookup_insert_of_ne,ne]
  have run : runOps m makeOps = some n := by
    let prefix_ : List Op := [.allocate 2,.allocate 3,.put ⟨3,0,0⟩,.put ⟨3,1,1⟩,.put ⟨3,2,2⟩,.put ⟨3,4,3⟩]
    have init : runOps m prefix_ = some ⟨reg,h.insert base row⟩ := by
      simp [prefix_,runOps,Op.apply,change,reg,stage,x,y,h,base,leaf,blank,←shape]
    change runOps m (prefix_ ++ [.put ⟨2,0,3⟩]) = some n
    rw [run_append,init]
    simp [runOps,Op.apply,change,reg,stage,atLeaf,shell,n]
  have rleaf : n.heap.lookup leaf = some shell := by simp [n]
  have rbase : n.heap.lookup base = some row := by simp [n,ne.symm,Finmap.lookup_insert_of_ne]
  have vertex : p ∈ vertexFinset {p} := mem_vertexFinset.mpr
    ((upperVertex_iff_erase (Finset.mem_singleton_self p)).mpr (by simp))
  obtain ⟨call,time,space⟩ := run_program makeOps m n run
  refine ⟨n,leaf,base,call,time,space,by simp [n,reg,stage],by simp [n,reg],oldLeaf,oldBase,ne,?_,?_,?_,?_⟩
  · simp [n,h,insertKeys,Finset.insert_comm]
  · intro i v lk
    have key := Finmap.mem_of_lookup_eq_some lk
    have nl : i ≠ leaf := fun eq => oldLeaf (eq ▸ key)
    have nb : i ≠ base := fun eq => oldBase (eq ▸ key)
    simpa [n,h,nl,nb,Finmap.lookup_insert_of_ne] using lk
  · intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    simpa [vertex,row] using rbase
  · exact ⟨shell,rleaf,by simp [shell],by simp [shell,blank,Merger.Physical.head],⟨row,rbase,rfl,rfl⟩,trivial⟩

/-- Read the visibility flag, then mark the input base as deleted. The caller
can inspect register 1 to decide whether to enter the visible cascade. -/
def markOps : List Op := [.read 0 4 1, .put ⟨0,3,0⟩]

theorem mark_call (m : Memory) (d : Directory) (S : Finset Point) (live : Point → Bool)
    (rep : d.Rep m.heap S live) (p : Point) (stored : p ∈ S) (input : m.regs 0 = .ptr (d.base p)) :
    ∃ n : Memory, ∃ call : (program markOps).Call (m.atPC markOps 0) (n.atPC markOps ⟨markOps.length, by omega⟩),
      call.time = 2 ∧ call.space ≤ m.heap.keys.card ∧ n.heap.keys = m.heap.keys ∧
      n.regs 1 = flag (d.base p) (decide (p ∈ vertexFinset S)) ∧
      d.Rep n.heap S (markBit live p) ∧ ∀ i ≠ d.base p, n.heap.lookup i = m.heap.lookup i := by
  let visible (q : Point) := decide (q ∈ vertexFinset S)
  let row (q : Point) := baseRow q (d.base q) (d.leaf q) (d.top q) (live q) (visible q)
  let reg := Function.update m.regs 1 (flag (d.base p) (visible p))
  let n : Memory := ⟨reg, m.heap.insert (d.base p) (Function.update (row p) 3 (.ptr (d.base p)))⟩
  have lookup (q) (hq : q ∈ S) : m.heap.lookup (d.base q) = some (row q) := rep q hq
  have before := lookup p stored
  have run : runOps m markOps = some n := by
    simp [markOps,runOps,Op.apply,change,input,before,n,reg,row,baseRow,Function.update]
  obtain ⟨call,time,space⟩ := run_program markOps m n run
  refine ⟨n,call,time,by simpa [markOps,Op.allocations] using space,?_,by simp [n,reg,visible],?_,
    fun i hi => Finmap.lookup_insert_of_ne _ hi⟩
  · exact (insertKeys ..).trans (Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some before))
  · intro q hq
    by_cases eq : q = p
    · subst q
      rw [show n.heap.lookup (d.base p) = some (Function.update (row p) 3 (.ptr (d.base p))) by simp [n]]
      congr 1
      funext j
      fin_cases j <;> simp [row,baseRow,flag,visible,markBit,Function.update]
    · have ne : d.base q ≠ d.base p := by
        intro collision
        have same := lookup q hq
        rw [collision,before] at same
        have coords := Option.some.inj same
        exact eq (Prod.ext (Word.scalar.inj (congrFun coords 0)).symm (Word.scalar.inj (congrFun coords 1)).symm)
      simpa [n,Finmap.lookup_insert_of_ne,ne,markBit,eq,row,visible] using lookup q hq

/-- Hidden deletion finishes at the flag test. The physical tree and every
merger locator survive, and its root still represents exactly the live hull. -/
theorem hidden_delete_call {σ : Type} (m : Memory) (d : Directory) (s : TraversalState σ)
    (live : Point → Bool) (rep : d.Rep m.heap s.store live) (root : RootLive s live)
    (p : Point) (member : p ∈ livePoints s live) (hidden : p ∉ UpperChain (livePoints s live))
    (input : m.regs 0 = .ptr (d.base p)) :
    let next := markBit live p
    ∃ n : Memory, ∃ call : (program markOps).Call (m.atPC markOps 0) (n.atPC markOps ⟨markOps.length, by omega⟩),
      call.time = 2 ∧ call.space ≤ m.heap.keys.card ∧ n.regs 1 = .nil ∧
      d.Rep n.heap s.store next ∧ RootLive s next ∧ livePoints s next = (livePoints s live).erase p ∧
      UpperChain (livePoints s next) = UpperChain (livePoints s live) ∧
      ∀ (ops : Merger.Operations σ) f, DeleteRun ops f live s p s false [] := by
  have absent : p ∉ UpperChain s.store := (root_chain s live root) ▸ hidden
  have notVertex : p ∉ vertexFinset s.store := fun h => absent (mem_upperChain.mpr (mem_vertexFinset.mp h))
  obtain ⟨n,c,t,space,_,bit,rows,_⟩ := mark_call m d s.store live rep p (Finset.mem_filter.mp member).1 input
  have nextRoot : RootLive s (markBit live p) := by
    intro q hv
    have ne : q ≠ p := fun eq => notVertex (eq ▸ hv)
    simpa [markBit,ne] using root q hv
  refine ⟨n,c,t,space,by simpa [notVertex,flag] using bit,rows,nextRoot,?_,
    (root_chain s _ nextRoot).symm.trans (root_chain s live root),fun _ _ => .hidden absent⟩
  ext q
  by_cases eq : q = p <;> simp [livePoints,markBit,eq]

end DCH.JoinDelete.Physical
