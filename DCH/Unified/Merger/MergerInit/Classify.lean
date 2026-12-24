module

public import DCH.Unified.Merger.MergerInit.Bundle
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Sweep

open Machine Ray

def inspect := branch 3 15 (lift (rClear 13))
  (branch 4 15 (lift (rClear 13)) (orient 3 4 0 13))

def classify := seq (scan mid (compareX 4 0 13)) inspect

variable {s : Mem} {f : Rows 10} {c : Slider} {p : TaggedPoint}

theorem inspect_runs (cfg : At f mid s c) (ctx : Context s)
    (inc : HeapSub f s.heap) (pt : point f (s.reg 0) p) :
    ∃ t, Run inspect s t (predClock polyOrient+23) s.size ∧ Fixed s t ∧
      (t.reg 13 = t.reg 14 ↔ below p c) := by
  have empty : Fixed s (s.put 13 .nil) :=
    ⟨rfl,by intro i _ ne;simp [Store.put,ne]⟩
  rcases c with ⟨_|⟨a,as⟩,front⟩
  · have e : s.reg 3 = .nil := cfg.prev
    refine ⟨_,?_,empty,by simp +decide [Store.put,ctx.lt,value,Ray.below]⟩
    unfold inspect
    apply Run.mono (cond (b:=true) (by simp [e,ctx.nil]) (bank (rClear_runs s 13)))
      (by omega) (max_le le_rfl le_rfl)
  have left : point f (s.reg 3) a := cfg.prev
  have ⟨_,l,_⟩ := left
  cases front with
  | nil =>
    have e : s.reg 4 = .nil := cfg.cur.head
    refine ⟨_,?_,empty,by simp +decide [Store.put,ctx.lt,value,Ray.below]⟩
    unfold inspect
    apply Run.mono (cond (b:=false) (by simp [l,ctx.nil])
      (cond (b:=true) (by simp [e,ctx.nil]) (bank (rClear_runs s 13))))
      (by omega) (by omega)
  | cons b bs =>
    have right : point f (s.reg 4) b := cfg.cur.head
    have ⟨_,r,_⟩ := right
    refine ⟨s.put 13 (value (turn a b p)),?_,⟨rfl,by intro i _ ne;simp [Store.put,ne]⟩,
      by simp +decide [Store.put,ctx.lt,value_inj,Ray.below]⟩
    unfold inspect
    apply Run.mono (cond (b:=false) (by simp [l,ctx.nil])
      (cond (b:=false) (by simp [r,ctx.nil])
        (orient_runs 13 (left.mono inc) (right.mono inc) (pt.mono inc)))) (by omega) (by omega)

theorem classify_runs (cfg : At f mid s c) (ctx : Context s)
    (inc : HeapSub f s.heap) (pt : point f (s.reg 0) p) :
    let z := advance p c
    ∃ t, Run classify s t (shotCost c z + predClock polyOrient + 1) s.size ∧
      Saved mid s t ∧ At f mid t z ∧ (t.reg 13 = t.reg 14 ↔ below p z) := by
  obtain ⟨u,go,save,pos⟩ := scan_runs (mid_check (pt.mono inc)) ctx inc cfg
  obtain ⟨t,run,fixed,flag⟩ := inspect_runs pos (save.ctx ctx) (by rw [save.heap];exact inc)
    (p:=p) (by rw [save.low 0 (by decide)];exact pt)
  refine ⟨_,(go.then run).mono ?_ (max_le le_rfl go.size),save.trans (fixed.saved mid),fixed.atPort pos,flag⟩
  dsimp only [shotCost,advance];omega

structure Live (s : Mem) (f : Rows 10) (ms : List Marker) (prev : Option TaggedPoint)
    (xs : List TaggedPoint) (c l r : Slider) : Prop where
  data : ∃ h, Data f h s ms
  src : Chain f (s.reg 0) xs
  prevPt : Maybe f (s.reg 1) prev
  middle : At f mid s c
  pair : Pair f s l r
  ctx : Context s

variable {ms : List Marker} {prev : Option TaggedPoint} {xs : List TaggedPoint} {l r : Slider}

def prepare := seq (lift (rRead 0 4 2)) classify

theorem prepare_runs (a : Live s f ms prev (p::xs) c l r) :
    let z := advance p c
    ∃ u h, Run prepare s u (shotCost c z + predClock polyOrient + 3) s.size ∧
      Data f h u ms ∧ point f (u.reg 0) p ∧ Maybe f (u.reg 1) prev ∧ Chain f (u.reg 2) xs ∧
      At f mid u z ∧ Pair f u l r ∧ Context u ∧ (u.reg 13 = u.reg 14 ↔ below p z) := by
  obtain ⟨h,data⟩ := a.data
  obtain ⟨i,v,ptr,lk,x,tail⟩ := a.src.peek
  have inc : HeapSub f s.heap := fun _ _ lk => data.inc _ _ (data.base _ _ lk)
  let t := s.put 2 (v 4)
  have pos : At f mid t c := by
    constructor
    · simpa +decide [mid,t,Store.put] using a.middle.prev
    simpa +decide [mid,t,Store.put] using a.middle.cur
  have ctx : Context t := by
    constructor <;> simp +decide [t,Store.put,a.ctx.nil,a.ctx.lt]
  obtain ⟨u,run,save,out,flag⟩ := classify_runs pos ctx inc (p:=p)
    (by simpa +decide [t,Store.put] using x)
  have reg (j : R) (m : j ∈ [0,1,5,6,7,8,9,10]) : u.reg j = s.reg j := by
    rw [save.reg _ (by revert j;decide) (by revert j;decide) (by revert j;decide) (by revert j;decide)]
    exact Function.update_of_ne (by revert j;decide : j ≠ 2) _ _
  refine ⟨_,h,((bank (rRead_runs s 0 4 2 ptr (inc _ _ lk))).then run).mono
    (by omega) (max_le le_rfl le_rfl),data.keep save.heap (reg _ (by decide)) (reg _ (by decide)),
    by rw [reg _ (by decide)];exact x,by rw [reg _ (by decide)];exact a.prevPt,
    by rw [save.low _ (by decide)];simpa [t,Store.put] using tail,out,⟨⟨?_,?_⟩,⟨?_,?_⟩,a.pair.x,a.pair.y⟩,
    save.ctx ctx,flag⟩
  · rw [reg _ (by decide)];exact a.pair.a.prev
  · rw [reg _ (by decide)];exact a.pair.a.cur
  · rw [reg _ (by decide)];exact a.pair.b.prev
  rw [reg _ (by decide)];exact a.pair.b.cur

end Sweep
end DCH.Unified.Merger.MergerInit
