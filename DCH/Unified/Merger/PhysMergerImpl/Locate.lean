module

public import DCH.Unified.Merger.PhysMergerImpl.Sources
public import DCH.Unified.Merger.MergerReplaceCycle.LocatePair
import all DCH.Unified.Merger.MergerReplaceCycle.LocatePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Source
open MergerReplace.Splice
open MergerReplaceCycle.Shared

variable {a b : Cut} {h f : Rows 10}

variable {d : Directory} {root dir phi key pub u v la lb : ℕ} {I : Inputs} {loc : LocatorTable}
    {p : Point} {side : Bool} {is js : List ℕ} {s : Mem}

theorem locatePair_runs (rep : Resident d dir I loc phi h) (exposed : p ∈ I.visible)
    (onSide : p ∈ I.side side) (shared : p ∈ I.side (!side)) (heap : s.heap = h ∪ f)
    (top : s.reg 9 = .ptr dir) (cur : s.reg 0 = .ptr (loc.locate p)) :
    ∃ t a b root, (locatePair side).Runs s t
        (7*(I.left.length+I.right.length)+27) s.size ∧
      t.heap = s.heap ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧
      t.reg 3 = .ptr root ∧ Ports t a b ∧ Pair a b h (d.base p) (loc.locate p) ∧
      a.field = (if a.parent = root then Seed.field side else 1) ∧
      b.field = (if b.parent = root then Seed.field (!side) else 1) := by
  have both : ∃ root u v is js, Route h dir root ∧
      Source h root side (d.base p) u (I.side side).length is ∧
      Source h root (!side) (d.base p) v (I.side (!side)).length js ∧ List.Disjoint is js ∧
      (loc.locate p = u ∨ loc.locate p = v) := by
    cases side
    · exact Source.sources rep exposed onSide shared
    obtain ⟨i,x,y,xs,ys,path,l,r,dis,e⟩ := Source.sources rep exposed shared onSide
    exact ⟨i,y,x,ys,xs,path,r,l,dis.symm,e.symm⟩
  obtain ⟨i,x,y,xs,ys,path,l,r,dis,e⟩ := both
  obtain ⟨w,run,hw,c,pack,save,key,ptr⟩ :=
    MergerReplaceCycle.Shared.enter_runs path heap top cur (rep.locator_base p exposed)
  obtain ⟨u,b,scan,keep,right,pa,va⟩ := find_runs r (hw.trans heap) ptr key
  let z := (u.put 12 (.ptr b.parent)).put 13 (.ptr b.victim)
  have moveRun : (park.toRoutine 8).Runs u z 3 u.size :=
    (Step.sound _ _ (by simp +decide [park,Step.exec,pa,va,z,Store.put])).1
  have p3 : z.reg 3 = .ptr i := by
    simp +decide [z,Store.put,keep.2 3 (by decide) (by decide) (by decide),ptr]
  have p2 : z.reg 2 = .ptr (d.base p) := by
    simp +decide [z,Store.put,keep.2 2 (by decide) (by decide) (by decide),key]
  obtain ⟨t,a,scan',keep',left,parent,victim⟩ :=
    find_runs (s:=z) l (keep.1.trans (hw.trans heap)) p3 p2
  have len : (I.side side).length + (I.side (!side)).length =
      I.left.length + I.right.length := by cases side <;> simp [Inputs.side,Nat.add_comm]
  have sz := run.output_size
  have su := scan.output_size
  have uz := moveRun.output_size
  refine ⟨t,a,b,i,(Routine.seq_runs 8 run (Routine.seq_runs 8 scan
    (Routine.seq_runs 8 moveRun scan'))).mono (by omega) (by omega),
    keep'.1.trans (keep.1.trans hw),?_,?_,?_,?_,⟨parent,victim,?_,?_⟩,
    pair_of_found l r dis e left right,left.slot,right.slot⟩
  all_goals rw [keep'.2 _ (by decide) (by decide) (by decide)]
  · simpa +decide [z,Store.put] using (keep.2 0 (by decide) (by decide) (by decide)).trans c
  · simpa +decide [z,Store.put] using (keep.2 1 (by decide) (by decide) (by decide)).trans pack
  · simpa +decide [z,Store.put] using (keep.2 9 (by decide) (by decide) (by decide)).trans save
  · exact p3
  all_goals simp +decide [z,Store.put]


end Source

end DCH.Unified.Merger.PhysMergerImpl
