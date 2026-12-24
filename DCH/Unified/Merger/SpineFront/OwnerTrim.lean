module
public import DCH.Unified.Merger.SpineFront.OwnerStock
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath CutList
open FingerTree24Mut (Step)

def slots : List Port := [50,51,52,53,54,55]
def trimOwners : Step 124 10 :=
  .seq (.clear 34) (.seq start (.seq (batch slots) commit))
def removeOwners := Routine.seq 0 (trimOwners.toRoutine 0) (collect slots)
def ownerTime := 301 + (1 + 6 * (oneCost + 3 + 6))

variable {x : Data} {root : ℕ} {base h k g f : Heap} {s : State} {a b : Lists} {row : Row}
  {z : SiteData} {o : OwnerRec}

theorem trimOwners_runs (chains : Chains h a) (sp : Split s.heap h f)
    (header : h.lookup root = some row) (l : row 4 = front (a false)) (r : row 5 = front (a true))
    (off : root ∉ both a) (cur : s.reg 31 = .ptr root)
    (input : ∀ j ∈ slots, s.reg j = .nil ∨ ∃ i ∈ both a, s.reg j = .ptr i) :
    ∃ t g, let b := prune a (slots.map s.reg)
      (trimOwners.toRoutine 0).Runs s t 300 s.size ∧
      Split t.heap (g.insert root (writeHeads row b)) f ∧ Trail h a g b ∧
      t.reg 34 = .nil ∧ slots.map t.reg = slots.map s.reg := by
  let u := (((s.put 34 .nil).put 0 .nil).put 3 (front (a false))).put 4 (front (a true))
  have first : start.exec (s.put 34 .nil) = some u := by
    simp +decide [start,Step.seqList,Step.exec,cur,sp.read header,Store.put,u,l,r]
  have save (j : Port) (m : j ∈ slots) : u.reg j = s.reg j := by
    simp [slots] at m;rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨v,w,go,part,tr,top,more⟩ := batch_exec (s:=u) (js:=slots) chains sp
    ⟨rfl,rfl,rfl⟩ (by decide) (fun j m => by rw [save j m];exact input j m)
  rw [List.map_congr_left save] at tr top
  have rootPtr : v.reg 31 = .ptr root := (more 31 (by decide)).trans cur
  obtain ⟨t,run,regs,out⟩ := publish part ((tr.same root off).trans header) rootPtr top
  have ev : trimOwners.exec s = some t := by
    rw [trimOwners,Step.exec,Step.exec,Option.bind_some,Step.exec,first,Option.bind_some,
      Step.exec,go];exact run
  have full := (Step.sound _ 0 ev).1
  have fee : trimOwners.cost ≤ 300 ∧ trimOwners.allocs = 0 := by decide
  rw [fee.2,Nat.add_zero] at full
  exact ⟨t,_,full.mono fee.1 le_rfl,out,tr,(congrFun regs _).trans (more 34 (by decide)),
    List.map_congr_left fun j m => (congrFun regs j).trans ((more j
      ((show ∀ i ∈ slots, 5 ≤ i.val by decide) j m)).trans (save _ m))⟩

theorem Box.trim (box : Box x z o h) (graph : Graph x root base) (mz : z ∈ x.both)
    (sub : both a ⊆ both (archives x)) (tr : Trail h a g b) (row : Row) :
    Box x z o (g.insert root row) := by
  have off (i) (m : i ∈ z.ids) : i ≠ root := fun e =>
    (List.nodup_cons.mp graph.unique).1 (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,mz,e ▸ m⟩))
  apply box.move
  · obtain ⟨q,rd,fields⟩ := box.sealedRow.trim tr
    exact ⟨_,(Finmap.lookup_insert_of_ne _ (off _ (by simp [SiteData.ids]))).trans rd,fields⟩
  intro i m
  have mem : i ∈ z.ids := (split_keys z).mem_iff.mpr (by
    simp only [controlKeys,box.own,Option.map_some,Option.toList_some,List.cons_append,List.nil_append]
    exact .tail _ m)
  rw [Finmap.lookup_insert_of_ne _ (off _ mem)]
  apply tr.same
  intro hit
  have old := sub hit
  rcases List.mem_cons.mp m with rfl|cnt
  · rw [both_eq] at old
    obtain ⟨y,my,e⟩ := List.mem_map.mp old
    obtain ⟨_,_,lk⟩ := (Scrubbing.site_old graph my).1
    rw [e,(owner_access graph mz box.own).2.1] at lk
    have diff := congrFun (Option.some.inj lk) 6
    contradiction
  exact (content_off graph (List.mem_flatMap.mpr ⟨z,mz,cnt⟩)).2.2 old

end Crossing

end DCH.Unified.Merger.SpineFront
