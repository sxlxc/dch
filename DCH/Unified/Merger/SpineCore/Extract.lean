module
public import DCH.Unified.Merger.SpineCore.Collect
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow ArchivePath HeapFrame DisjointCoreFront
open FingerTree24Mut (Step)
namespace Extract

variable {x : Data} {h f : Heap} {root : ℕ} {l xs r : List ℕ} {s : State}

def extract : Step 124 10 := .seq collect (.seq bridge (.seq (batch cells) commit))
def extractSlabRoutine := extract.toRoutine 0

theorem arguments (saved : Saved s h root l xs r) (sub : xs ⊆ both (archives x)) :
    ∀ j ∈ cells, s.reg j = .nil ∨ ∃ i ∈ both (archives x), s.reg j = .ptr i := by
  intro j m
  have mem := List.mem_map_of_mem (f:=s.reg) m
  rw [recorded saved.data,words] at mem
  rcases List.mem_append.mp mem with hit|nil
  · obtain ⟨i,n,e⟩ := List.mem_map.mp hit
    exact .inr ⟨_,sub n,e.symm⟩
  exact .inl (List.mem_replicate.mp nil).2

theorem extract_exec (rd : Ready x root h) (eq : addresses x = l ++ (xs ++ r))
    (lo : 1 ≤ xs.length) (hi : xs.length ≤ 24) (sp : Split s.heap h f)
    (rootPtr : s.reg 31 = .ptr root) (cur : s.reg 5 = front (xs ++ r)) (stop : s.reg 6 = front r) :
    ∃ t k, extract.exec s = some t ∧ Split t.heap k f ∧
      Unlinked x root h k l xs r ∧ Saved t h root l xs r := by
  obtain ⟨u,one,part,hd,sv⟩ := collect_exec rd eq lo hi sp rootPtr cur stop
  have path := rd.walk.1
  rw [eq] at path
  obtain ⟨v,two,split,regs⟩ := bridge_exec part path hd.1 sv.before sv.after
  have data : Saved v h root l xs r := sv.keep (fun j _ => congrFun regs j)
  have top : heads v (archives x) := by unfold heads;rw [regs];exact hd
  have sub : xs ⊆ both (archives x) := by
    intro i m
    apply rd.sub
    rw [eq];simp [m]
  obtain ⟨w,g,three,out,tr,head,save⟩ := batch_exec (gap_chains rd.chains) split top
    (js:=cells) (by decide) (arguments data sub)
  rw [recorded data.data] at tr head
  have rootEq := (tr.same root rd.off).trans ((gap_same (h:=h) (outer_sub rd eq) root rd.off).trans rd.header)
  obtain ⟨t,four,same,final⟩ := publish out rootEq (data.keep save).rootPtr head
  refine ⟨t,_,?_,final,unlinked rd eq tr,(data.keep save).keep (fun j _ => congrFun same j)⟩
  rw [extract,Step.exec,one,Option.bind_some,Step.exec,two,Option.bind_some,Step.exec,three]
  exact four

theorem extract_price : extract.allocs = 0 ∧ extract.cost ≤ 4096 := by decide

theorem extractSlab_runs (rd : Ready x root h) (eq : addresses x = l ++ (xs ++ r))
    (lo : 1 ≤ xs.length) (hi : xs.length ≤ 24) (sp : Split s.heap h f)
    (rootPtr : s.reg 31 = .ptr root) (cur : s.reg 5 = front (xs ++ r)) (stop : s.reg 6 = front r) :
    ∃ t k, extractSlabRoutine.Runs s t 4096 s.size ∧ Split t.heap k f ∧
      Unlinked x root h k l xs r ∧ Saved t h root l xs r := by
  obtain ⟨t,k,ev,part,log,save⟩ := extract_exec rd eq lo hi sp rootPtr cur stop
  have run := (Step.sound _ 0 ev).1
  rw [extract_price.1,Nat.add_zero] at run
  exact ⟨_,_,run.mono extract_price.2 le_rfl,part,log,save⟩


end Extract

end DCH.Unified.Merger.SpineCore
