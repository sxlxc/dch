module
public import DCH.Unified.Merger.Splitter.ClosedEntries
public import DCH.Unified.Merger.Splitter.ClosedDynamic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

/-! ## Closed single blocks and fresh packets

* `closeTreeRoutine_runs` and `reclaimClosedTreeRoutine_runs` use the open
  tree's 32-register convention. The only live input to unsealing is port 0.
* `queryTreeRoutine_runs` takes descriptors in ports 4 and 5. Port 29 is nil
  on pause and one on success. The answer carries both the one-based scalar
  rank (15) and the physical leaf (1 and 21). The four open ports are
  0, 24, 25 and 26. The entry-based versions hide mutable leaf addresses.
* The machine fuses replay with scanning. It saves the bracket, ranks and
  actual pointers on a twelve-cell retirement spine. It advances along the
  leaf links using addition, subtraction and comparison. In a narrowing
  round it advances while twice the current rank plus one is below the
  sum of the bounds. `replay_rank` proves agreement with every trial budget.
  Unsealing frees the whole spine before the first oracle call. Only a
  suspension builds a new spine. No temporary power stack is needed.
* `dynamicOracleStageRoutine_runs` uses port 30 for the first right item
  and 31 for the packet cursor. The caller frames the right tree. Only a
  right turn consumes a packet row, via the releasing `transferCell`.
-/

open Junction

/-- Preserve key and payload in 30 and 31 and stage the endpoint arguments
in 2 and 3 for the tree primitive. Its 28-register bank leaves both saved
values available to the inclusive extension. -/
def prepareSplitStep : Micro := .seqList [.copy 2 30,.copy 3 31,.copy 24 2,.copy 25 3]

theorem prepareSplit_runs {s : Mem} {xs : List Item} {p i : ℕ} {h f : Rows} {m : Item}
    (o : OpenTreeRep s xs p h f) (lo : 0 < i) (idx : xs[i-1]? = some m)
    (addr : s.reg 1 = .ptr m.addr) (key : s.reg 2 = .scalar m.key) (pay : s.reg 3 = m.payload) :
    ∃ t root pre suf, (prepareSplitStep.toRoutine 27).Runs s t 7 s.size ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ xs = pre ++ m :: suf ∧ pre.length+1 = i ∧
      xs.take i = pre ++ [m] ∧ xs.drop (i-1) = m :: suf ∧
      Tree24Model root (pre ++ m :: suf) p h ∧ t.reg 0 = .ptr root ∧ t.reg 1 = .ptr m.addr ∧
      t.reg 2 = firstPtr xs ∧ t.reg 3 = lastPtr xs ∧
      t.reg 30 = .scalar m.key ∧ t.reg 31 = m.payload ∧
      1 + min pre.length (m :: suf).length ≤ splitAllowance xs.length i := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp idx
  have tail : xs.drop (i-1) = m :: xs.drop i := by
    rw [List.drop_eq_getElem_cons lt,e,Nat.sub_add_cancel lo]
  have split : xs = xs.take (i-1) ++ m :: xs.drop i := by rw [←tail,List.take_append_drop]
  have take : xs.take i = xs.take (i-1) ++ [m] := by
    simpa only [Nat.sub_add_cancel lo,e] using List.take_succ_eq_append_getElem lt
  have len : (xs.take (i-1)).length = i-1 := by rw [List.length_take,min_eq_left lt.le]
  obtain ⟨root,_,_,rt,_,_,model,_⟩ := o.tree (List.ne_nil_of_mem (List.mem_of_getElem? idx))
  let t := (((s.put 30 (.scalar m.key)).put 31 m.payload).put 2 (firstPtr xs)).put 3 (lastPtr xs)
  have run : (prepareSplitStep.toRoutine 27).Runs s t 7 s.size :=
    (Step.sound _ _ (by simp +decide [prepareSplitStep,Step.seqList,Step.exec,Store.put,t,
      key,pay,o.left,o.right])).1
  refine ⟨t,root,_,_,run,o.heap,o.disj,split,by omega,take,tail,by rw [←split];exact model,
    ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | solve | simp +decide [t,Store.put,rt,addr]
    | rw [len,←tail,List.length_drop];exact distance_le_allowance ..

/-- Move the right tree into the immutable base of the packet without
reading, relinking or reallocating any packet cell. -/
theorem framePacket {b f g : Rows} {ys : List Item} (pkt : Packet f ys g)
    (d : b.Disjoint g) : Packet (b ∪ f) ys (b ∪ g) := by
  induction pkt with
  | nil => exact .nil
  | @cons i ys g r _ fresh key pay next safe ih =>
    have no : i.addr ∉ b := fun m => d _ m (Finmap.mem_insert.mpr (.inl rfl))
    have tail : b.Disjoint g := fun j m n => d _ m (Finmap.mem_insert.mpr (.inr n))
    rw [Finmap.union_comm_of_disjoint d,←Finmap.insert_union,←Finmap.union_comm_of_disjoint tail]
    exact .cons (ih tail) (fun m => (Finmap.mem_union.mp m).elim no fresh) key pay next safe

/-- The stage's value equation is exactly the measured tower transfer.
This comparison needs no injectivity assumption on payload words. -/
theorem transferred {xs ys ls : List Item} {m : ℕ} (z : Dynamic.Joined Word)
    (left : Dynamic.items z.left = xs.map Item.payload) (fresh : z.fresh = ys.map Item.payload)
    (moved : values ls = values (xs ++ ys.take m)) (bound : m ≤ ys.length) :
    let r := Dynamic.transfer z m
    Dynamic.items r.1.left = ls.map Item.payload ∧ r.1.fresh = (ys.drop m).map Item.payload ∧
      r.1.right = z.right ∧ r.1.rows = z.rows ∧ r.1.start = z.start+m ∧ r.1.stop = z.stop ∧
      2*m+r.2+r.1.saved ≤ z.saved+5 := by
  obtain ⟨rows,start,stop,credit⟩ := Dynamic.transfer_spec z (k:=m) (by simpa [fresh] using bound)
  refine ⟨?_,?_,rfl,rows,start,stop,credit⟩
  · have eq := congrArg (List.map Prod.snd) moved
    simp [values,Function.comp_def] at eq
    simp only [Dynamic.transfer,(Dynamic.append_spec _ _).1,left,fresh]
    exact eq.symm
  · simp [Dynamic.transfer,fresh]

end DCH.Unified.Merger.Splitter.ClosedTree
