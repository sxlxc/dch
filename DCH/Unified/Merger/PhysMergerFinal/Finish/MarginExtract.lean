module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginRemove
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open ArchivePath SpineCore.Extract
open TieBookWrapper (Row)
open FingerTree24Mut (Step)
variable {x : Data} {h f k g : Heap} {root : ℕ} {l xs r : List ℕ} {s t : ArchivePath.State}

theorem Present.extract_exec (rd : Present x root h l xs r)
    (lo : 1 ≤ xs.length) (hi : xs.length ≤ 24) (sp : Split s.heap h f)
    (rootPtr : s.reg 31 = .ptr root) (cur : s.reg 5 = front (xs ++ r)) (stop : s.reg 6 = front r) :
    ∃ t k, extract.exec s = some t ∧ Split t.heap k f ∧
      Removed x root h k l xs r ∧ Saved t h root l xs r := by
  obtain ⟨u,one,part,hd,sv⟩ := rd.collect_exec lo hi sp rootPtr cur stop
  have path := rd.walk.1
  obtain ⟨v,two,split,regs⟩ := bridge_exec part path hd.1 sv.before sv.after
  have data : Saved v h root l xs r := sv.keep (fun j _ => congrFun regs j)
  have top : ArchivePath.heads v (archives x) := by unfold ArchivePath.heads;rw [regs];exact hd
  have sub : xs ⊆ both (archives x) := by
    intro i m
    apply rd.sub
    simp [m]
  obtain ⟨w,g,three,out,tr,head,save⟩ := batch_exec (gap_chains rd.heads.1) split top
    (js:=cells) (by decide) (arguments data sub)
  rw [recorded data.data] at tr head
  obtain ⟨row,hdr,_,_⟩ := rd.heads.2
  have rootEq := (tr.same root rd.off).trans ((gap_same (h:=h) rd.subset root rd.off).trans hdr)
  obtain ⟨t,four,same,final⟩ := publish out rootEq (data.keep save).rootPtr head
  refine ⟨t,_,?_,final,rd.remove hdr tr,(data.keep save).keep (fun j _ => congrFun same j)⟩
  rw [SpineCore.Extract.extract,Step.exec,one,Option.bind_some,Step.exec,two,Option.bind_some,Step.exec,three]
  exact four

theorem Present.extractSlab_runs (rd : Present x root h l xs r)
    (lo : 1 ≤ xs.length) (hi : xs.length ≤ 24) (sp : Split s.heap h f)
    (rootPtr : s.reg 31 = .ptr root) (cur : s.reg 5 = front (xs ++ r)) (stop : s.reg 6 = front r) :
    ∃ t k, extractSlabRoutine.Runs s t 4096 s.size ∧ Split t.heap k f ∧
      Removed x root h k l xs r ∧ Saved t h root l xs r := by
  obtain ⟨t,k,ev,part,log,save⟩ := rd.extract_exec lo hi sp rootPtr cur stop
  have run := (Step.sound _ 0 ev).1
  rw [extract_price.1,Nat.add_zero] at run
  exact ⟨_,_,run.mono extract_price.2 le_rfl,part,log,save⟩


end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
