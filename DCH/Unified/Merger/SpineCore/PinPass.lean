module
public import DCH.Unified.Merger.SpineCore.Head
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}
variable {s y : Machine} {a b head_ : Word}

def preserve : Op := .seqList [.copy 0 16,.copy 9 17,.copy 1 21]
def beginLane (d : Bool) : Op := .seqList [.read 17 (if d then 1 else 0) 18,.copy 21 19,.clear 20]
def finish : Op := .seq (.copy 16 0) (.copy 17 9)
def pass (d : Bool) : Program := .seq 20 ((beginLane d).toRoutine 20) scan
def charge (x : Data) (d : Bool) := 6 + budget ((x.lane d).length + (spine x).length)

theorem pass_runs (live : LiveGraph x r base g tab) (sv : Survey x r g τ c)
    (st : State x g h) (sp : Split s.heap h f) (hdr : h.lookup r = some (headerRow x))
    (start : Finished s a (.ptr r) (ptr (spine x))) (d : Bool) :
    ∃ u k, (pass d).Runs s u (charge x d) s.size ∧ Finished u a (.ptr r) (ptr (spine x)) ∧
      State x g k ∧ Split u.heap k f ∧ Result x τ c h k (x.lane d) (spine x) ∧
      k.lookup r = some (headerRow x) := by
  let y := ((s.put 18 (Ends.first (x.lane d))).put 19 (ptr (spine x))).put 20 .nil
  have ev : (beginLane d).exec s = some y := by
    cases d <;> simp +decide [beginLane,Step.seqList,Step.exec,Store.put,y,start.root,
      sp.read hdr,start.head] <;> rfl
  have cur : Cursor y a (.ptr r) (ptr (spine x)) (x.lane d) (spine x) :=
    ⟨start.tape,start.root,rfl,rfl,rfl,start.head⟩
  obtain ⟨u,k,go,done_,state,part,res⟩ := scan_runs (s:=y) live sv _ (pre:=[]) (l:=[]) rfl rfl
    st sp cur le_rfl
  have one : ((beginLane d).toRoutine 20).Runs s y 5 s.size := (Step.sound _ _ ev).1
  refine ⟨_,_,(Routine.seq_runs 20 one go).mono le_rfl (max_le le_rfl le_rfl),
    done_,state,part,res,(res.off r ?_).trans hdr⟩
  intro n
  obtain ⟨v,mv,eq⟩ := List.mem_map.mp n
  exact (away live.graph (inAll mv)).1 eq

theorem combine (graph : Graph x r base) (one : Result x τ c h g (x.lane false) (spine x))
    (two : Result x τ c g k (x.lane true) (spine x)) :
    Pins x τ c k ∧ ∀ i, i ∉ x.all.map Loc.cache → k.lookup i = h.lookup i := by
  constructor
  · intro v mv active z mz pos diff
    rcases List.mem_append.mp mv with m|m
    · have nd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).1).1).1).2.1
      rw [Data.all,List.map_append] at nd
      have ne := fun n => (List.nodup_append.mp nd).2.2 _ (List.mem_map_of_mem m) _ n rfl
      unfold Extract.Pin
      rw [two.off _ ne]
      exact one.made v m active z mz pos diff
    exact two.made v m active z mz pos diff
  intro i n
  rw [Data.all,List.map_append,List.mem_append,not_or] at n
  exact (two.off _ n.2).trans (one.off _ n.1)

end Pin

end DCH.Unified.Merger.SpineCore.Init
