module

public import DCH.FingerTree.UpdateProgram
public import DCH.Merger.Program
import Mathlib.Tactic

/-! Walk left along a resolved union arc, preferring a stored incoming bridge.
Prepending each existing locator to the transferred output gives increasing
geometric order. Releasing the output restores the original heap exactly. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Publish
open PointerMachine FingerTree.Code FingerTree.Code.Flow
open scoped Classical

def blocks (s : Fin 5) : Block (Fin 5) :=
  match s.val with
  | 0 => ⟨[],.equal 0 1 4 1⟩
  | 1 => ⟨[.allocate 6,.put ⟨6,0,0⟩,.put ⟨6,1,2⟩,.copy 6 2,.read 0 2 4],.equal 4 3 2 3⟩
  | 2 => ⟨[.read 0 8 0],.go 0⟩
  | 3 => ⟨[.copy 4 0],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev program : Program where
  machine := Flow.machine blocks
  createLabel := entry blocks 0
  replaceLeft := entry blocks 0
  replaceRight := entry blocks 0
  port := ⟨fun i => (⟨i.val,by omega⟩ : Fin 10),fun _ _ h => Fin.ext (congrArg (Fin.val (n:=10)) h)⟩
  field := ⟨fun i => (⟨i.val,by omega⟩ : Fin 9),fun _ _ h => Fin.ext (congrArg (Fin.val (n:=9)) h)⟩

def successor (rec : Fin 9 → Word) : Word := if rec 2 = .nil then rec 8 else rec 2

/-- The stop locator is excluded. An absent bridge falls back to the
intra-chain predecessor. No neighbor beyond the terminating guard is read. -/
inductive Walk (h : Storage) (stop : Word) : Word → List ℕ → Prop
  | done : Walk h stop stop []
  | take {i : ℕ} {record : Fin 9 → Word} {xs} (live : h.lookup i = some record)
      (before : Word.ptr i ≠ stop) (next : Walk h stop (successor record) xs) :
      Walk h stop (.ptr i) (i::xs)

inductive Allocated (base : Storage) : Storage → List ℕ → Prop
  | nil : Allocated base base []
  | push {h ids} (prev : Allocated base h ids) (i : ℕ) (rec : Fin 9 → Word) (fresh : i ∉ h.keys) :
      Allocated base (h.insert i rec) (i::ids)

theorem Allocated.listed {h base ids} (b : Allocated base h ids) : ∀ i ∈ ids, i ∈ h.keys := by
  induction b with
  | nil => simp
  | push b j r fresh ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | there
    · simp [insertKeys]
    · exact insertKeys .. ▸ Finset.mem_insert_of_mem (ih _ there)

theorem Allocated.nodup {h base ids} (b : Allocated base h ids) : ids.Nodup := by
  induction b with
  | nil => simp
  | push b j r fresh ih => exact List.nodup_cons.mpr ⟨fun mem => fresh (b.listed _ mem),ih⟩

theorem Allocated.erase {h base ids} (b : Allocated base h ids) :
    ids.foldl (fun m a => m.erase a) h = base := by
  induction b with
  | nil => rfl
  | push b i r fresh ih =>
    simp only [List.foldl_cons]
    apply Eq.trans _ ih
    congr 1
    apply Finmap.ext_lookup
    intro x
    by_cases e : x=i
    · subst x
      rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr fresh]
    · rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]

theorem Allocated.size {h base ids} (b : Allocated base h ids) : h.keys.card = base.keys.card+ids.length := by
  induction b with
  | nil => simp
  | push b i r fresh ih => simp [insertKeys,Finset.card_insert_of_notMem fresh,ih,Nat.add_assoc]

theorem Allocated.lookup {h base ids} (b : Allocated base h ids) {i : ℕ} {r : Fin 9 → Word}
    (live : base.lookup i = some r) : h.lookup i = some r := by
  induction b with
  | nil => exact live
  | push b j r fresh ih =>
    have ne : i ≠ j := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some ih)
    simp [Finmap.lookup_insert_of_ne,ne,ih]

private theorem extend_nodes {h : Storage} {i : ℕ} {r : Fin 9 → Word} (fresh : i ∉ h.keys)
    {head nodes locs} (ok : Nodes program h head nodes locs) : Nodes program (h.insert i r) head nodes locs := by
  induction ok with
  | nil => exact .nil
  | @cons j a v ns as look data tail ih =>
    have ne : j ≠ i := fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some look)
    exact .cons (by simpa [Finmap.lookup_insert_of_ne,ne] using look) data ih

abbrev At (b : Fin 5) (m : Memory) := Flow.state blocks (entry blocks b) m

private theorem visit {m : Memory} {i : ℕ} {rec : Fin 9 → Word}
    (ptr : m.regs 0 = .ptr i) (live : m.heap.lookup i = some rec) (notStop : .ptr i ≠ m.regs 1)
    (zero : m.regs 3 = .nil) :
    ∃ t : Memory, ∃ cell : Fin 9 → Word,
      Trace program.machine (At 0 m) (At 0 t) 9 (m.heap.keys.card+1) ∧
      t.heap = m.heap.insert m.fresh cell ∧ cell 0 = .ptr i ∧ cell 1 = m.regs 2 ∧
      t.regs 0 = successor rec ∧ t.regs 1 = m.regs 1 ∧ t.regs 2 = .ptr m.fresh ∧ t.regs 3 = .nil := by
  let cell := Function.update (Function.update (fun _ : Fin 9 => Word.nil) 0 (.ptr i)) 1 (m.regs 2)
  let mem := m.heap.insert m.fresh cell
  let regs := Function.update (Function.update (Function.update m.regs 6 (.ptr m.fresh)) 2 (.ptr m.fresh)) 4 (rec 2)
  let tmp : Memory := ⟨regs,mem⟩
  let t : Memory := ⟨Function.update regs 0 (successor rec),mem⟩
  have ne : i ≠ m.fresh := fun eq => m.fresh_absent (eq ▸ Finmap.mem_of_lookup_eq_some live)
  have size : mem.keys.card = m.heap.keys.card+1 := by simp [mem,insertKeys,Finset.card_insert_of_notMem m.fresh_absent]
  have a := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,ptr,notStop])
  have ops : runOps m (blocks 1).ops = some tmp := by
    simp [blocks,runOps,Op.apply,change,Function.update,ptr,ne,Finmap.lookup_insert_of_ne,live,
      tmp,regs,mem,cell,Finmap.insert_insert]
  have b := block blocks (b:=1) (dst:=if rec 2 = .nil then 2 else 3) ops
    (by simp [blocks,Jump.target,tmp,regs,Function.update,zero])
  have c : Trace program.machine (At (if rec 2 = .nil then 2 else 3) tmp) (At 0 t) 2 mem.keys.card := by
    by_cases bridge : rec 2 = .nil
    · simp only [ite_eq_left bridge]
      have ok : runOps tmp (blocks 2).ops = some t := by
        simp [blocks,runOps,Op.apply,t,tmp,regs,mem,Function.update,ne,Finmap.lookup_insert_of_ne,live,ptr,successor,bridge]
      simpa [blocks,Op.allocations,tmp] using block blocks (b:=2) (dst:=0) ok rfl
    · simp only [ite_eq_right bridge]
      have ok : runOps tmp (blocks 3).ops = some t := by simp [blocks,runOps,Op.apply,t,tmp,regs,Function.update,successor,bridge]
      simpa [blocks,Op.allocations,tmp] using block blocks (b:=3) (dst:=0) ok rfl
  refine ⟨t,cell,?_,rfl,by simp [cell,Function.update],by simp [cell],by simp [t],by simp [t,regs,Function.update],
    by simp [t,regs,Function.update],by simp [t,regs,Function.update,zero]⟩
  simpa [blocks,Op.allocations,size] using (a.then_ b).then_ c

theorem run {base : Storage} {stop cur : Word} {xs : List ℕ} (w : Walk base stop cur xs)
    (m : Memory) (ns acc : List ℕ) (built : Allocated base m.heap ns)
    (nodes : Nodes program m.heap (m.regs 2) ns acc) (ptr : m.regs 0 = cur)
    (limit : m.regs 1 = stop) (zero : m.regs 3 = .nil) :
    ∃ t : Memory, ∃ ids, Trace program.machine (At 0 m) (At 4 t) (9*xs.length+1) (m.heap.keys.card+xs.length) ∧
      Allocated base t.heap ids ∧ Nodes program t.heap (t.regs 2) ids (xs.reverse++acc) := by
  induction w generalizing m ns acc with
  | done =>
    have seg := block blocks (b:=0) (dst:=4) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,ptr,limit])
    exact ⟨m,ns,by simpa [blocks] using seg,built,by simpa using nodes⟩
  | @take i rec xs live before tail ih =>
    obtain ⟨n,cell,path,heap,h0,h1,next,keep,hd,nul⟩ := visit ptr (built.lookup live) (limit ▸ before) zero
    have fresh : m.fresh ∉ m.heap.keys := m.fresh_absent
    have bn : Allocated base n.heap (m.fresh::ns) := heap ▸ built.push _ _ fresh
    have newNodes : Nodes program n.heap (n.regs 2) (m.fresh::ns) (i::acc) := by
      rw [hd,heap]
      apply Nodes.cons (record:=cell) (by simp) h0
      exact h1 ▸ extend_nodes fresh nodes
    obtain ⟨t,ids,rest,finished,out⟩ := ih n _ _ bn newNodes next (keep.trans limit) nul
    have size : n.heap.keys.card = m.heap.keys.card+1 := by rw [heap,insertKeys,Finset.card_insert_of_notMem fresh]
    refine ⟨t,ids, (path.then_ rest).weaken ?_ ?_,finished,by simpa using out⟩
    · simp only [List.length_cons]; omega
    · rw [size]; simp; omega

/-- From the rightmost fresh vertex the program returns exactly the fresh
locator sequence in increasing order, costing nine instructions per vertex
and one final test. Output marshalling reclaims every allocated cell. -/
theorem publish_run {xs : List ℕ} {m : Memory} (walk : Walk m.heap (m.regs 1) (m.regs 0) xs)
    (outEmpty : m.regs 2 = .nil) (null : m.regs 3 = .nil) :
    ∃ r : CallResult program.machine.State, program.evaluates (At 0 m) r ∧ r.output = xs.reverse ∧
      r.time ≤ 9*xs.length+1 ∧ r.peak ≤ m.heap.keys.card+xs.length ∧ r.state.heap = m.heap := by
  obtain ⟨t,ids,path,built,nodes⟩ := run walk m [] [] .nil (outEmpty ▸ Nodes.nil) rfl rfl null
  obtain ⟨c,ht,hs⟩ := path.call (halt blocks (b:=4) rfl rfl t)
  have n : Nodes program t.heap (t.regs 2) ids xs.reverse := by simpa using nodes
  let last := At 4 t
  let r : CallResult program.machine.State := ⟨{last with heap:=m.heap},xs.reverse,c.time,c.space⟩
  exact ⟨r,⟨last,c,⟨ids,n,built.nodup,by simp [r,last]; exact built.erase.symm⟩,rfl,rfl⟩,rfl,ht,hs,rfl⟩

end DCH.Merger.Publish
