module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutAlloc
import Mathlib.Tactic

/-! Commit a surviving long cut after the join. No lookup of a changed
link or old owner is needed. All new coordinates came from assessment. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}

open Probe (TableWidth TableMem)
open Tip (Register Scratch)


variable {ls rs a : Register} {k base : Heap}

def writePoint : Step 8 10 := .seqList
  [.write 4 0 2,.write 4 1 6,.write 4 2 7,.write 4 3 5,.write 4 4 5,
    .write 4 5 5,.write 4 6 5,.write 4 7 5,.write 4 8 5,.write 4 9 5]

def commit (east : Bool) : Step 8 10 :=
  .ifEq 0 5 .skip (.seq writePoint (reset east))

def commitBoth := Banks.join ((commit false).toRoutine 4) ((commit true).toRoutine 4) 4
def commitTime := (commit false).cost+1+(commit true).cost

def Targets (w : Work root I J K G u b flip p xs h f s out) (g : Heap) :=
  (∀ v ∈ w.data.lane b, v.addr ∈ g.keys) ∧
    ∀ c ∈ w.data.cuts b, ∀ i ∈ c.ids, i ∈ g.keys

theorem Targets.ext (w : Work root I J K G u b flip p xs h f s out) : Targets w w.ext := by
  have pins := front_pinned w.post (base:=w.ext) (fun _ _ h => h) b
  constructor
  · intro v mv
    obtain ⟨_,_,e⟩ := List.append_of_mem mv
    obtain ⟨_,lk,_⟩ := pins.links _ _ _ e
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  intro c mc i mi
  obtain ⟨⟨left,right⟩,_,_,_,_,_,lk,_⟩ := pins.pins _ _ mc
  rw [Finmap.mem_keys]
  simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at mi
  rcases mi with rfl|rfl|rfl
  · exact Finmap.mem_of_lookup_eq_some lk
  · exact Finmap.mem_of_lookup_eq_some left
  exact Finmap.mem_of_lookup_eq_some right

set_option maxHeartbeats 800000 in
theorem writePoint_exec (snap : Snapshot east c v a) (nil : a 5 = .nil)
    (live : (tip east c).cache ∈ g.keys) :
    writePoint.exec ⟨a,g⟩ = some ⟨a,g.insert (tip east c).cache (cutPointRow v.point)⟩ := by
  obtain ⟨q,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  obtain ⟨x,_,dst,y,z⟩ := snap
  simp [writePoint,Step.seqList,Step.exec,dst,x,y,z,nil,lk]
  congr 1
  funext j
  fin_cases j <;> simp +decide [cutPointRow]

theorem commit_exec (ready : Assessed w east a) (live : a 0 ≠ a 5 → Targets w g) :
    ∃ k, (commit east).exec ⟨a,g⟩ = some ⟨a,k⟩ ∧ Tried w east g ⟨a,k⟩ := by
  rcases ready.seen.1 with nil|⟨i,hit⟩
  · have eq := nil.trans (ready.miss nil).symm
    refine ⟨_,Step.exec_ifEq_true eq (Step.exec_skip _),ready.seen,rfl,fun _ => rfl,?_⟩
    intro j h
    have bad : Word.nil = .ptr j := nil.symm.trans h
    contradiction
  obtain ⟨c,l,r,v,mc,rfl,tip_,pos,ptr,iff,flag,saved⟩ := ready.hit i hit
  by_cases more : Place.More w.data b c v
  · rw [ite_eq_left more] at flag
    have diff : a 0 ≠ a 5 := by simp [hit,flag]
    obtain ⟨verts,targets⟩ := live diff
    have cut := targets c mc _ List.mem_cons_self
    have target := targets c mc (tip east c).cache (by cases east <;> simp [Cut.ids,tip])
    have change_ := writePoint_exec (saved more) flag target
    let n : Scratch := ⟨a,g.insert (tip east c).cache (cutPointRow v.point)⟩
    have keys : n.heap.keys = g.keys := by
      change (g.insert _ _).keys = _
      rw [keys_insert_eq,Finset.insert_eq_of_mem target]
    have put := reset_exec (m:=n) east hit ptr (saved more).2.1 (keys.symm ▸ cut)
      (keys.symm ▸ verts _ pos.live)
    have back : (n.put 5 .nil).reg = a := by
      simp [n,Store.put,←flag]
    rw [back] at put
    have final : (installed g east c v).keys = g.keys := by
      rw [installed,updField_keys,updField_keys]
      exact keys
    refine ⟨installed g east c v,Step.exec_ifEq_false diff
      (Step.exec_seq change_ put),ready.seen,final,?_,?_⟩
    · intro h
      exact (diff (h.trans flag.symm)).elim
    intro j e
    obtain rfl := Word.ptr.inj (hit.symm.trans e)
    exact ⟨c,l,r,v,mc,rfl,tip_,pos,hit,ptr,final,iff,(ite_eq_left more).symm⟩
  rw [ite_eq_right more] at flag
  refine ⟨_,Step.exec_ifEq_true (hit.trans flag.symm) (Step.exec_skip _),ready.seen,rfl,
    fun _ => rfl,?_⟩
  intro j e
  obtain rfl := Word.ptr.inj (hit.symm.trans e)
  exact ⟨c,l,r,v,mc,rfl,tip_,pos,hit,ptr,rfl,iff,(ite_eq_right more).symm⟩

theorem one_hit (old : Chords w.x b) (left : Assessed w false ls) (right : Assessed w true rs) :
    ls 0 = .nil ∨ rs 0 = .nil := by
  rcases left.seen.1 with nil|⟨i,hit⟩
  · exact .inl nil
  rcases right.seen.1 with nil|⟨j,found⟩
  · exact .inr nil
  obtain ⟨_,mc,tc,_⟩ := (left.seen.2 i).mp hit
  obtain ⟨_,mz,tz,_⟩ := (right.seen.2 j).mp found
  exact (Tip.single w old mc tc mz tz).elim

theorem Assessed.clear (ready : Assessed w east a) (different : a 0 ≠ a 5) :
    a 0 ≠ .nil ∧ a 5 = .nil := by
  have ne : a 0 ≠ .nil := fun e => different (e.trans (ready.miss e).symm)
  obtain ⟨i,hit⟩ := ready.seen.1.resolve_left ne
  obtain ⟨_,_,_,_,_,_,_,_,_,_,flag,_⟩ := ready.hit _ hit
  refine ⟨ne,?_⟩
  rw [flag]
  split
  · rfl
  next short =>
    rw [ite_eq_right short] at flag
    exact (different (hit.trans flag.symm)).elim

theorem commitBoth_runs (old : Chords w.x b) (left : Assessed w false ls)
    (right : Assessed w true rs)
    (live : ls 5 = .nil → rs 5 = .nil → Targets w g) :
    ∃ k dst, commitBoth.Runs (Banks.store ls rs g) (Banks.store ls rs dst) commitTime g.keys.card ∧
      Tried w false g ⟨ls,k⟩ ∧ Tried w true k ⟨rs,dst⟩ ∧
      (ls 0 = .nil ∨ rs 0 = .nil) ∧ dst.keys = g.keys := by
  have one := one_hit old left right
  obtain ⟨k,l,first⟩ := commit_exec (g:=g) left (by
    intro diff
    obtain ⟨ne,miss⟩ := left.clear diff
    exact live miss (right.miss (one.resolve_left ne)))
  obtain ⟨dst,r,last⟩ := commit_exec (g:=k) right (by
    intro diff
    obtain ⟨ne,miss⟩ := right.clear diff
    have off := one.resolve_right ne
    rw [show k = g from first.2.2.1 off]
    exact live (left.miss off) miss)
  exact ⟨_,_,(Banks.runs 4 (Step.sound _ 4 l).1 (Step.sound _ 4 r).1).mono le_rfl
    (max_le le_rfl (congrArg Finset.card first.2.1).le),first,last,one,last.2.1.trans first.2.1⟩

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
