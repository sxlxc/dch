module

public import DCH.Unified.Merger.MergerInit.PackEntries
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Packed

open Gaps

def body : CertRefine.Program := .seq 8 (rRead 0 3 2)
  (.seq 8 entries (.seq 8 (rCopy 0 2) (.seq 8 (both 0) (rCopy 2 0))))

def loop : CertRefine.Program := repeatWhileNeq 0 8 8 body

variable {f : Rows 10} {s : Mem} {xs : List Cell} {i : ℕ} {r : Row}
    {es : List Exit} {bs : List Band}

theorem body_runs (a : Out f s xs) (p : s.reg 0 = .ptr i) (lk : f.lookup i = some r)
    {x y : SymX} (lo : Gaps.column f (r 0) x) (hi : Gaps.column f (r 1) y)
    (items : Entries f .nil es (r 3)) :
    ∃ t, body.Runs s t (169*es.length+175) (s.size+4*es.length+4) ∧
      Out f t (band ⟨x,y,es⟩ ++ xs) ∧ t.reg 0 = r 2 := by
  have rd := rRead_runs s 0 3 2 p (a.inc _ _ lk)
  let u := s.put 2 (r 3)
  have b : Out f u xs := a.keep rfl (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  obtain ⟨v,go,c,z⟩ := entries_runs b (by simp [u,Store.put]) (backwards items)
  let w := v.put 2 (v.reg 0)
  have e : Out f w _ := c.keep rfl (by simp +decide [w,Store.put]) (by simp +decide [w,Store.put])
  have pt : w.reg 2 = .ptr i := by simp +decide [w,Store.put,z,u,p]
  obtain ⟨t,run,d,_,cur⟩ := both_runs e pt lk 0 lo hi
  have su : u.size = s.size := rfl
  have sw : w.size = v.size := rfl
  have sv := go.output_size
  have st := run.output_size
  have all := Routine.seq_runs 8 rd (Routine.seq_runs 8 go (Routine.seq_runs 8 (rCopy_runs v 0 2)
    (Routine.seq_runs 8 run (rCopy_runs t 2 0))))
  refine ⟨_,all.mono (by omega) (by omega),?_,by simp [Store.put,cur]⟩
  simp only [band,List.append_assoc]
  rw [List.append_assoc] at d
  exact d.keep rfl (by simp +decide [Store.put]) (by simp +decide [Store.put])

theorem split_length (l h : SymX) (es : List Exit) :
    (Gaps.split l h es).length = 2*es.length+1 := by
  induction es generalizing l with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    simp [Gaps.split,ih];omega

theorem loop_runs {w} (a : Out f s xs) (p : s.reg 0 = w) (b : Records f w bs) :
    let n := (bs.flatMap Band.gaps).length
    ∃ t, loop.Runs s t (177*n+1) (s.size+4*n) ∧ Out f t (bs.flatMap band ++ xs) := by
  induction b generalizing s xs with
  | nil => exact ⟨s,(whileNeq_done (p.trans a.nil.symm)).mono le_rfl le_rfl,a⟩
  | @snoc i r l u lo hi es bs lk x y v z entries _ ih =>
    obtain ⟨t,go,out,e⟩ := body_runs a p lk ⟨l,x,v⟩ ⟨u,y,z⟩ entries
    obtain ⟨k,run,c⟩ := ih out e
    have ne : s.reg 0 ≠ s.reg 8 := by simp [p,a.nil]
    have sz := go.output_size
    simp only [List.flatMap_append,List.flatMap_singleton,List.length_append,List.append_assoc]
    have len : (Band.gaps ⟨lo,hi,es⟩).length = 2*es.length+1 := split_length ..
    exact ⟨_,(whileNeq_step ne go run).mono (by omega) (by omega),c⟩

def beginList : Step 16 10 := .seq (.clear 1) (.clear 8)

theorem begin_runs (s : Mem) : ∃ t, (beginList.toRoutine 8).Runs s t 3 s.size ∧
    Out s.heap t [] ∧ t.reg 0 = s.reg 0 := by
  let t := (s.put 1 .nil).put 8 .nil
  have ev : beginList.exec s = some t := by simp [beginList,Step.exec,t]
  refine ⟨_,(Step.sound _ _ ev).1,⟨⟨∅,by simp [t,Store.put],fun _ m _ => Finmap.notMem_empty m,
    ?_⟩,?_⟩,?_⟩
  · rw [show t.reg 1 = .nil by simp +decide [t,Store.put]];exact .nil
  all_goals simp +decide [t,Store.put]

def bands : CertRefine.Program := .seq 8 (beginList.toRoutine 8) loop

theorem bands_runs (b : Records s.heap (s.reg 0) bs) :
    let n := (bs.flatMap Band.gaps).length
    ∃ t, bands.Runs s t (177*n+5) (s.size+4*n) ∧ Out s.heap t (bs.flatMap band) := by
  obtain ⟨u,go,a,e⟩ := begin_runs s
  obtain ⟨t,run,c⟩ := loop_runs a e b
  have sz := go.output_size
  exact ⟨_,(Routine.seq_runs 8 go run).mono (by omega) (by omega),by simpa using c⟩

end Packed
end DCH.Unified.Merger.MergerInit
