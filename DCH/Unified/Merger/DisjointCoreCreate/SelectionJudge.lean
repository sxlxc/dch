module
public import DCH.Unified.Merger.DisjointCoreCreate.SelectionCommit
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

theorem judge_runs (a : Ready B f s (g::gs) (m::ms) p bs xs) :
    ∃ t, Run judge s t (3*symCmpXClock+31) s.size ∧
      Ready B f t (g::gs) (m::ms) p bs xs ∧ Judged t p m g := by
  obtain ⟨i,r,head,rd,x,y,_,_⟩ := Selection.peek a.stream.basic
  have b : ∃ j v, s.reg 1 = .ptr j ∧ f.lookup j = some v ∧ column f (v 0) g.lo ∧
      column f (v 1) g.hi := by
    have z := a.bounds
    generalize s.reg 1 = w at *
    cases z with | cons l o h _ => exact ⟨_,_,rfl,l,o,h⟩
  obtain ⟨j,v,ptr,lk,l,h⟩ := b
  let u := (((s.put 3 (v 0)).put 4 (v 1)).put 5 (r 3)).put 6 (r 0)
  let w := u.put 13 (value (order p m))
  let z := w.put 15 (value (symCmpX m.origin g.hi))
  let t := z.put 9 (value (symCmpX g.lo m.origin))
  have first : Run (lift (load.toRoutine 8)) s u 7 s.size :=
    bank (Step.sound _ _ (by simp +decide [load,Step.seqList,Step.exec,head,ptr,
      a.mem.inc _ _ rd,a.mem.inc _ _ lk,u,Store.put])).1
  have o : Previous u.heap (u.reg 2) p := by
    rw [show u.reg 2 = s.reg 2 by simp +decide [u,Store.put]]
    cases p with
    | none => exact a.last
    | some _ => exact col_mono a.last a.mem.inc
  have second : Run overlap u w (symCmpXClock+7) u.size :=
    overlap_runs (m:=m) o (by simpa +decide [u,Store.put] using col_mono y a.mem.inc)
      (by simp +decide [u,Store.put,a.nil]) (by simp +decide [u,Store.put,a.lt])
  have third : Run (compareCols 5 4 15) w z (symCmpXClock+6) w.size :=
    compareCols_runs (x:=m.origin) (y:=g.hi) 15
      (by simpa +decide [w,u,Store.put] using col_mono x a.mem.inc)
      (by simpa +decide [w,u,Store.put] using col_mono h a.mem.inc)
  have last : Run (compareCols 3 5 9) z t (symCmpXClock+6) z.size :=
    compareCols_runs (x:=g.lo) (y:=m.origin) 9
      (by simpa +decide [z,w,u,Store.put] using col_mono l a.mem.inc)
      (by simpa +decide [z,w,u,Store.put] using col_mono x a.mem.inc)
  refine ⟨t,(first.then (second.then (third.then last))).mono (by omega)
    (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl))),⟨a.toBuilt.keep rfl ?_,?_,?_,?_,a.sub,a.gates⟩,?_⟩
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp +decide [t,z,w,u,Store.put]
  · simpa +decide [t,z,w,u,Store.put] using a.bounds
  · simpa +decide [t,z,w,u,Store.put] using a.stream
  · simpa +decide [t,z,w,u,Store.put] using a.last
  constructor
  · cases p <;> simp +decide [t,z,w,u,Store.put,a.lt,value_inj,accept,order,symLtX]
  · simp +decide [t,z,w,u,Store.put,a.lt,value_inj,symLtX]
  simp +decide [t,z,w,u,Store.put,a.lt,value_inj,symLtX]

end DCH.Unified.Merger.MergerInit.Retain
