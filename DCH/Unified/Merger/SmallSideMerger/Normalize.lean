module

public import DCH.Unified.Merger.SmallSideMerger.ScrubShape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)

namespace Scrub
open Release

def code : CertRefine.Program := .seq 8 (pass 0) (pass 1)

theorem runs {s : Mem} {d : Directory} {I : Inputs} {xs ys vs : List Cell}
    {side : Bool} {h frame : Rows 10} (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame)
    (raw : RawGraph d I xs ys vs h) (x : Back h 3 .nil xs) (v : Back h 4 .nil vs)
    (p : Ports s side xs ys vs) (last : s.reg 4 = lastPtr xs)
    (sp : Spare h (xs ++ ys) xs vs) :
    ∃ t g, code.Runs s t (27*(xs.length+ys.length)+7) s.size ∧
      t.heap = g ∪ frame ∧ g.Disjoint frame ∧ Graph d I xs ys vs g ∧
      Ports t side xs ys vs ∧ t.reg 4 = lastPtr xs ∧ t.reg 11 = s.reg 11 := by
  obtain ⟨k,a,b,keys,nd⟩ := raw.cover
  obtain ⟨nx,ny,apart⟩ := List.nodup_append.mp nd
  obtain ⟨u,m,one,hu,keep,mk,me⟩ := pass_runs heap dis a nx p.partner p.hull p.nil
  have sep : m.Disjoint frame := by rwa [rows_disjoint_iff_keys,mk,← rows_disjoint_iff_keys]
  have th : Thread m k ys := b.lift fun i mem => by
    rw [me,ite_eq_right (show i ∉ ids k xs from fun z => apart _ z _ mem rfl)]
  obtain ⟨t,g,two,ht,save,gk,ge⟩ := pass_runs hu sep th ny
    ((keep 1 (by decide) (by decide) (by decide)).trans p.short)
    ((keep 2 (by decide) (by decide) (by decide)).trans p.hull)
    ((keep 8 (by decide) (by decide) (by decide)).trans p.nil)
  have chg : Washed h g (head vs) := by
    intro i r lk
    have mem : i ∈ h.keys := Finmap.mem_of_lookup_eq_some lk
    rw [← keys,List.mem_toFinset,List.mem_append] at mem
    rw [ge,me,lk]
    rcases mem with ha|hb
    · have no : i ∉ ids k ys := fun z => apart _ ha _ z rfl
      simp [no,ha]
    have no : i ∉ ids k xs := fun z => apart _ z _ hb rfl
    simp [no,hb]
  have saved : Keeps s t := fun i j l z => (save i j l z).trans (keep i j l z)
  have small := one.output_size
  refine ⟨t,g,(Routine.seq_runs 8 one two).mono (by omega) (by omega),ht,
    by rwa [rows_disjoint_iff_keys,gk,← rows_disjoint_iff_keys],
    graph raw x v sp (gk.trans mk) chg,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals rw [saved _ (by decide) (by decide) (by decide)]
  all_goals first | exact p.partner | exact p.short | exact p.hull | exact p.flag | exact p.nil | exact last

end Scrub
end DCH.Unified.Merger.SmallSideMerger
