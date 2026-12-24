module
public import DCH.Unified.Merger.DisjointCoreCreate.SelectionBook
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit.Retain
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open CertRefine PerturbCmp MergerBands SymbolicCreate
open FingerTree24Mut (Step)
open scoped Classical
open MergerInit.Machine MergerInit.Ray MergerBands.Gaps
open Selection (Previous Bounds Owned col_mono grow finish bandRow ignoreRow skip judge Judged
  load overlap order overlap_runs)
variable {B : Book} {C : Caches} {s : Mem} {f : Rows 10} {gs : List SymGap} {ms : List Marker} {p : Option SymX}
    {bs : List Band} {xs : List Exit} {g : SymGap} {m : Marker}

theorem finish_runs (a : Ready B f s (g::gs) ms p bs xs) :
    ∃ t, Run (lift (finish.toRoutine 8)) s t 19 (s.size+1) ∧
      Ready B f t gs ms p (bs ++ [⟨g.lo,g.hi,xs⟩]) [] := by
  have peek : ∃ i r, s.reg 1 = .ptr i ∧ f.lookup i = some r ∧ column f (r 0) g.lo ∧
      column f (r 1) g.hi ∧ Bounds f (r 2) gs := by
    generalize e : s.reg 1 = w
    have b := a.bounds;rw [e] at b
    cases b with | cons l x y z => exact ⟨_,_,rfl,l,x,y,z⟩
  obtain ⟨i,r,head,rd,lo,hi,tail⟩ := peek
  let j := s.heap.keys.sup Nat.succ
  let v := bandRow (r 0) (r 1) (s.reg 10) (s.reg 11)
  let u := (((((s.put 3 (r 0)).put 4 (r 1)).put 1 (r 2)).put 15 (.ptr j)).put 10 (.ptr j)).put 11 .nil
  let t : Mem := ⟨u.reg,s.heap.insert j v⟩
  have lk := a.mem.inc _ _ rd
  have exec : finish.exec s = some t := by
    simp +decide [finish,Step.seqList,Step.exec,head,lk,t,u,j,v,bandRow,directoryRow,Store.put]
  have fresh : j ∉ s.heap := fresh_notMem_heap _
  have more : HeapSub s.heap t.heap := grow fresh
  have inc : HeapSub f t.heap := fun _ _ l => more _ _ (a.mem.inc _ _ l)
  have low : Col B t.heap (r 0) g.lo := ⟨col_mono lo inc,fun p e =>
    ((a.gates g (by simp) p).1 e).elim⟩
  have high : Col B t.heap (r 1) g.hi := ⟨col_mono hi inc,fun p e =>
    ((a.gates g (by simp) p).2 e).elim⟩
  have stored : t.heap.lookup j = some v := Finmap.lookup_insert _
  have ptr : t.reg 10 = .ptr j := by simp +decide [t,u,Store.put]
  refine ⟨t,bank (Step.sound _ _ exec).1,⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,a.sub,fun z hz => a.gates z (List.mem_cons_of_mem _ hz)⟩⟩
  · rw [ptr,show t.reg 12 = s.reg 12 by simp +decide [t,u,Store.put]]
    exact a.mem.band fresh (by simp [v,bandRow,directoryRow])
  · rw [ptr]
    exact .snoc stored (by simpa [v,bandRow,directoryRow] using low)
      (by simpa [v,bandRow,directoryRow] using high)
      (by simpa [v,bandRow] using a.entries.mono more)
      (by simpa [v,bandRow,directoryRow] using a.rows.mono more)
  · rw [show t.reg 11 = .nil by simp [t,u,Store.put]];exact .nil _
  · simp +decide [t,u,Store.put,a.nil]
  · simp +decide [t,u,Store.put,a.lt]
  · simpa +decide [t,u,Store.put] using tail
  · simpa +decide [t,u,Store.put] using a.stream
  simpa +decide [t,u,Store.put] using a.last

theorem peek (a : Stream C f (s.reg 0) (m::ms)) :
    ∃ i r, s.reg 0 = .ptr i ∧ f.lookup i = some r ∧ column f (r 3) m.origin ∧
      column f (r 0) m.left ∧ column f (r 1) m.right ∧ Saved C f (r 3) m ∧ Stream C f (r 2) ms := by
  generalize s.reg 0 = w at *
  cases a with | cons l x y z a w => exact ⟨_,_,rfl,l,x,y,z,a,w⟩

theorem skip_runs (a : Ready B f s gs (m::ms) p bs xs) (b : Bool) (test : accept p m = b) :
    ∃ t, Run (ignoreRow b) s t 3 s.size ∧
      Ready B f t gs ms (if b then some m.right else p) bs xs := by
  obtain ⟨i,r,head,rd,_,_,hi,_,tail⟩ := peek a.stream
  let t := if b then (s.put 2 (r 1)).put 0 (r 2) else s.put 0 (r 2)
  have ev : (skip b).exec s = some t := by
    cases b <;> simp +decide [skip,Step.exec,head,a.mem.inc _ _ rd,t,Store.put]
  have keep : Built B f t bs xs := by
    apply a.toBuilt.keep
    · cases b <;> rfl
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> cases b <;> simp +decide [t,Store.put]
  refine ⟨t,?_,keep,?_,?_,?_,?_,a.gates⟩
  · cases b
    · exact (bank (Step.sound _ _ ev).1).mono (by decide) le_rfl
    exact bank (Step.sound _ _ ev).1
  · cases b <;> simpa +decide [t,Store.put] using a.bounds
  · cases b <;> simpa +decide [t,Store.put] using tail
  · cases b
    · simpa +decide [t,Store.put] using a.last
    simpa +decide [t,Store.put,Previous] using hi
  intro z hz
  apply a.sub
  cases b <;> simp [greedy,test] <;> first | exact hz | exact .inr hz

end DCH.Unified.Merger.MergerInit.Retain
