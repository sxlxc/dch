module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowSlices
import Mathlib.Tactic

/-! A proof-only address map for the stitched chain. Its defining graph consists of old wing pointers and the actual fresh middle samples. No lookup by geometric point is run. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

theorem address_map (rows : List HullScan.Row) (ok : (rows.map Prod.snd).Nodup) :
    ∃loc : Point→ℕ,∀p∈rows,loc p.2=p.1 := by
  induction rows with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons p ps ih =>
    obtain ⟨prior,sorted⟩ := List.nodup_cons.mp ok
    obtain ⟨loc,eq⟩ := ih sorted
    refine ⟨Function.update loc p.2 p.1,?_⟩
    intro q hit
    rcases List.mem_cons.mp hit with rfl|m
    · exact Function.update_self ..
    have ne : q.2≠p.2 := fun same => prior (same ▸ List.mem_map_of_mem m)
    exact (Function.update_of_ne ne ..).trans (eq q m)

structure Thread (h : Storage) (xs : List Point) (loc : Point→ℕ) : Prop where
  rows : ∀p∈xs,Sample h (loc p) p
  unique : (xs.map loc).Nodup
  paths : Doubly h (xs.map loc)

theorem thread {s : Mem} {base a c b L loc}
    (joined : JoinedChain s base a c b loc)
    (order : L.Pairwise fun p q : Point => p.1<q.1) (shape : L=a.reverse++c++b) :
    ∃addr,Thread s.heap L addr ∧ ∀p∈a++b,addr p=loc p := by
  let row (p : Point) := (loc p,p)
  let zs := a.reverse.map row ++ joined.middle ++ b.map row
  have points : zs.map Prod.snd=L := by simp [zs,List.map_append,List.map_map,row,Function.comp_def,joined.values,shape]
  have unique : (zs.map Prod.snd).Nodup := points ▸ order.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  obtain ⟨addr,good⟩ := address_map zs unique
  have names : L.map addr=(a.reverse.map loc)++(joined.middle.map Prod.fst)++b.map loc := by
    have eq : (zs.map Prod.snd).map addr=zs.map Prod.fst := by
      rw [List.map_map]
      exact List.map_congr_left good
    rw [points] at eq
    simpa [zs,List.map_append,List.map_map,row,Function.comp_def] using eq
  have same (p) (hit : p∈a++b) : addr p=loc p := by
    apply good (row p)
    rcases List.mem_append.mp hit with onA|onB
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mpr onA)))
    exact List.mem_append_right _ (List.mem_map_of_mem onB)
  refine ⟨addr,⟨?_,names ▸ joined.unique,names ▸ joined.threads⟩,same⟩
  intro p mem
  rw [shape,List.mem_append,List.mem_append,List.mem_reverse] at mem
  by_cases m : p∈a++b
  · rw [same _ m];exact joined.exterior _ m
  have middle : p∈c := by simp only [List.mem_append,not_or] at m; exact (mem.resolve_right m.2).resolve_left m.1
  rw [←joined.values] at middle
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp middle
  rw [good q (List.mem_append_left _ (List.mem_append_right _ mq))]
  exact joined.samples _ mq

theorem Thread.divide {h L loc c a b} (th : Thread h L loc)
    (shape : L=a.reverse++b) {s : Mem} (heap : s.heap=h) (base : Finset ℕ) (empty : c=[]) :
    Nonempty (JoinedChain s base a c b loc) := by
  subst c;subst h
  have ids : L.map loc=a.reverse.map loc++([].map (Prod.fst : HullScan.Row→ℕ))++b.map loc := by
    simp [shape]
  refine ⟨⟨[],rfl,by simp,by simp,?_,ids ▸ th.unique,ids ▸ th.paths⟩⟩
  intro p hp
  apply th.rows
  simpa [shape] using hp

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
