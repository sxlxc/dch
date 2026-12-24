module

public import DCH.Unified.Merger.MergerInit.Commit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Selection

open Machine Gaps

def load : Step 16 10 := .seqList [.read 1 0 3,.read 1 1 4,.read 0 3 5,.read 0 0 6]
def overlap := branch 2 8 (lift (rCopy 14 13)) (compareCols 2 6 13)
def judge := seq (lift (load.toRoutine 8))
  (seq overlap (seq (compareCols 5 4 15) (compareCols 3 5 9)))

def order (p : Option SymX) (m : Marker) :=
  match p with
  | none => Ordering.lt
  | some x => symCmpX x m.left

variable {s : Mem} {f : Rows 10} {gs : List SymGap} {ms : List Marker} {p : Option SymX}
    {bs : List Band} {xs : List Exit} {g : SymGap} {m : Marker}

theorem overlap_runs (a : Previous s.heap (s.reg 2) p)
    (b : column s.heap (s.reg 6) m.left) (nil : s.reg 8 = .nil) (lt : s.reg 14 = value .lt) :
    Run overlap s (s.put 13 (value (order p m))) (symCmpXClock+7) s.size := by
  cases p with
  | none =>
    have run := bank (rCopy_runs s 14 13)
    rw [lt] at run
    apply Run.mono (cond (b:=true) (i:=2) (j:=8) (p:=lift (rCopy 14 13))
      (q:=compareCols 2 6 13) (by simp [nil,show s.reg 2 = .nil from a]) run)
    · omega
    exact max_le le_rfl le_rfl
  | some x =>
    have h : s.reg 2 ≠ s.reg 8 := by
      obtain ⟨i,e,_⟩ := a
      simp [e,nil]
    exact (cond (b:=false) (p:=lift (rCopy 14 13)) (q:=compareCols 2 6 13)
      (by simp [h] : s.reg 2 = s.reg 8 ↔ false = true) (compareCols_runs 13 a b)).mono
      (by omega) (max_le le_rfl le_rfl)

structure Judged (s : Mem) (p : Option SymX) (m : Marker) (g : SymGap) : Prop where
  selected : s.reg 13 = s.reg 14 ↔ accept p m
  below : s.reg 15 = s.reg 14 ↔ symLtX m.origin g.hi
  above : s.reg 9 = s.reg 14 ↔ symLtX g.lo m.origin

theorem judge_runs (a : Ready f s (g::gs) (m::ms) p bs xs) :
    ∃ t, Run judge s t (3*symCmpXClock+31) s.size ∧
      Ready f t (g::gs) (m::ms) p bs xs ∧ Judged t p m g := by
  obtain ⟨i,r,head,rd,x,y,_,_⟩ := peek a.stream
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
    (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl))),⟨a.toBuilt.keep rfl ?_,?_,?_,?_⟩,?_⟩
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

end Selection
end DCH.Unified.Merger.MergerInit
