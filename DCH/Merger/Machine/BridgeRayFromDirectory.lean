module

public import DCH.Merger.Machine.BridgeRayDirectory

/-! Dispatch a directed bridge repair using only the retained directory
and source headers. Reloading its canonical finger and neighbor takes
constant time and does not modify the directory. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open scoped Classical

def peek (g left : Bool) : Code := .seq (beginMove g left)
  (.branch (.equal 22 5) (assign (.clear 23)) (load 22 (field left) 23))

theorem peek_exec (g left : Bool) (s : Mem) (xs : Bool→List Cell) (roots : Bool→ℕ) (dir : ℕ)
    (threads : ∀ i,Thread s.heap (roots i) (xs i)) (tipHdr : s.reg (header (!g))=.ptr (roots (!g)))
    (table : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs) (nil_ : s.reg 5=.nil) :
    ∃ u,(peek g left).exec s=some u ∧ u.heap=s.heap ∧ positioned u (atRay xs g left) ∧
      u.reg 36=word (tipOf (xs (!g)) left) ∧ ∀ k,k∉[22,23,36] → u.reg k=s.reg k := by
  let X := oriented left (xs g)
  let o := tipOf (xs (!g)) left
  let cur := atRay xs g left
  let v := (s.put 22 (word cur.head?)).put 36 (word o)
  let u := v.put 23 (word cur.tail.head?)
  have a : (load 38 (fingerField g left) 22 : Code).exec s=some (s.put 22 (word cur.head?)) := read_exec table (cache (g,left))
  have b : (load (header (!g)) (endField left) 36 : Code).exec (s.put 22 (word cur.head?))=some v :=
    read_exec ((Function.update_of_ne (by cases g <;> decide : header (!g)≠22) ..).trans tipHdr) (endpoint_read (threads _) left)
  have rd : (beginMove g left).exec s=some v := by simp only [beginMove,Script.exec,a,Option.bind_some,b]
  have subset : cur<:+X := by
    change atTip X left o<:+X
    cases h : o with
    | none => exact ⟨X,by simp [atTip]⟩
    | some c => exact frontier_suffix ..
  obtain ⟨pre,cut⟩ := subset
  have ls : Links s.heap (field left) (cur.map Cell.addr) .nil := by
    have rows : Links s.heap (field left) ((pre++cur).map Cell.addr) .nil := cut ▸ (oriented_rows (threads g) left).1
    rw [List.map_append,links_append] at rows;exact rows.2
  refine ⟨u,?_,rfl,⟨rfl,rfl⟩,rfl,?_⟩
  · rw [peek,Script.exec,rd,Option.bind_some]
    cases h : cur with
    | nil =>
      have stop : (Comparison.equal 22 5).target v=some true := by simp [Comparison.target,v,Store.put,h,word,nil_]
      simp [Script.exec,stop,assign,Atom.exec,Assignment.eval,u,h,word]
    | cons c cs =>
      have yes : (Comparison.equal 22 5).target v=some false := by simp [Comparison.target,v,Store.put,h,word,nil_]
      have w : v.reg 22=.ptr c.addr := by simp [v,Store.put,h,word]
      have row : read v.heap c.addr (field left)=some (word cur.tail.head?) := by
        rw [h] at ls ⊢;have hd := ls.1
        cases cs <;> exact hd
      simp only [Script.exec,yes]
      exact read_exec w row
  · intro k h;simp only [List.mem_cons,not_or] at h;simp [u,v,Store.put,h]

def directoryDispatch (g left : Bool) : Routine R F := .seq 5 ((peek g left).code 5) (cachedDispatch g left)

theorem from_directory (s : Mem) (J : Inputs) (g left : Bool) (gp : GeneralPosition J.points) (ex : exclusive J)
    (xs : Bool→List Cell) (roots : Bool→ℕ) (threads : ∀ i,Thread s.heap (roots i) (xs i))
    (pts : ∀ i,(xs i).map Cell.point=UpperChain (J.side i).toFinset) (headers : ∀ i,s.reg (header i)=.ptr (roots i))
    (dir : ℕ) (table : s.reg 38=.ptr dir) (cache : Directory s.heap dir xs)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (lo hi : Option Cell) (gl : s.reg 1=word lo) (gh : s.reg 3=word hi)
    (lv : ∀ c∈lo,HasPayload s.heap c) (hv : ∀ c∈hi,HasPayload s.heap c)
    (bank : Bool→List Saved) (saved : ∀ i,SavedRows s i (xs i) (bank i))
    (loc : Point→ℕ) (lookup : ∀ i,∀ c∈xs i,read s.heap c.addr 2=some (.ptr (loc c.point)))
    (alive : ∀ i,∀ c∈xs i,loc c.point∈s.heap.keys) :
    ∃ (t : Mem) (e : Option ExecutedSearch),
      (directoryDispatch g left).Runs s t ((peek g left).cost+1+((acceptedProbe left).cost+2+extra g left e)) s.size ∧
      e.isSome=(requested g left J lo hi).isSome ∧ Directory t.heap dir xs ∧ (e=none → t.heap=s.heap) ∧
      ∀ w∈e,∃ z,requested g left J lo hi=some z ∧ Assigned J z w.finish ∧ Launched J bank w ∧
        t.heap=setField s.heap (loc w.finish.2) 5 (.ptr (loc w.finish.1)) ∧ read t.heap (loc w.finish.2) 5=some (.ptr (loc w.finish.1)) := by
  obtain ⟨u,rd,heap,cur,tip_,regs⟩ := peek_exec g left s xs roots dir threads (headers _) table cache nil_
  have keep (i) : SavedRows u i (xs i) (bank i) := let h := saved i
    ⟨h.fits,h.live,h.sep,fun f => heap ▸ h.rows f,fun f => (regs _ (by cases i <;> cases f <;> decide)).trans (h.heads f)⟩
  have hdr (i) := (regs (header i) (by cases i <;> decide)).trans (headers i)
  obtain ⟨t,e,run,count,skip_,finish⟩ := cached_dispatch u J g left gp ex xs roots (heap ▸ threads) pts hdr cur tip_ ((regs 5 (by decide)).trans nil_)
    ((regs 19 (by decide)).trans zero) lo hi ((regs 1 (by decide)).trans gl) ((regs 3 (by decide)).trans gh) (heap ▸ lv) (heap ▸ hv)
    bank keep loc (heap ▸ lookup) (heap ▸ alive)
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  refine ⟨t,e,(Routine.seq_runs 5 (Script.sound _ 5 rd).1 run).mono le_rfl (by simp [size]),count,?_,fun no => (skip_ no).trans heap,?_⟩
  · cases h : e with
    | none => exact (skip_ h).trans heap ▸ cache
    | some w =>
      obtain ⟨_,_,_,_,wrote,link⟩ := finish w h
      intro i
      have live : loc w.finish.2∈u.heap.keys := by rw [←set_keys u.heap (loc w.finish.2) 5 (.ptr (loc w.finish.1)),←wrote];exact Finmap.mem_of_lookup_eq_some (fetch link).choose_spec.1
      have ne : rayField i≠5 := by obtain ⟨a,b⟩ := i;cases a <;> cases b <;> decide
      rw [wrote,set_read live];simp [ne,heap,cache i]
  · intro w m
    obtain ⟨z,hit,assign_,start,write,link⟩ := finish w m
    exact ⟨z,hit,assign_,start,heap ▸ write,link⟩

end DCH.Merger.Physical.BridgeCode.RayScan
