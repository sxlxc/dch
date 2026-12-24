module
public import DCH.Unified.Merger.DisjointCoreWindow.CacheTest
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}
open FingerTree24Mut (Step)

def detect : Step 124 10 := .seq
  (.seqList [.read 16 7 0,.read 0 2 1,.clear 6]) (.seq (testEnd 45 true) (testEnd 47 false))

theorem detect_exec {s : State} {k : Heap} {rec_ : IncidentRec}
    (graph : Graph x r k) (rd : PivotRows a rec_ w) (sp : Split s.heap w f)
    (node : s.reg 16 = .ptr a.pivot.node) (nil : s.reg 8 = .nil)
    (ml : lo ∈ x.all) (mr : hi ∈ x.all)
    (l : EndRead s x lo 45) (h : EndRead s x hi 47)
    (used : Uses x a ↔ matchesEnd x lo true a.pivot ∨ matchesEnd x hi false a.pivot) :
    ∃ t, detect.exec s = some t ∧ t.heap = s.heap ∧
      (∀ i : Fin 124, i = 4 ∨ 7 ≤ i.val → t.reg i = s.reg i) ∧
      (t.reg 6 = .nil ↔ ¬ Uses x a) := by
  obtain ⟨_,lk,_,_,tag⟩ := rd.node
  let v := ((s.put 0 (.ptr a.pivot.addr)).put 1 (.ptr a.pivot.cache)).put 6 .nil
  have start : EndRead v x lo 45 := ⟨by simpa +decide [v,Store.put] using l.1,l.2⟩
  have blank : v.reg 8 = .nil := by simpa +decide [v,Store.put] using nil
  have key : v.reg 1 = .ptr a.pivot.cache := by simp +decide [v,Store.put]
  obtain ⟨y,one,hp,keep,bit⟩ := testEnd_exec start graph ml blank key true
  have second : EndRead y x hi 47 := by
    refine ⟨(keep _ (by decide) (by decide)).trans ?_,?_⟩
    · simpa +decide [v,Store.put] using h.1
    rw [hp];exact h.2
  obtain ⟨t,two,eq,rest,flag⟩ := testEnd_exec second graph mr
    ((keep _ (by decide) (by decide)).trans blank) ((keep _ (by decide) (by decide)).trans key) false
  refine ⟨t,?_,eq.trans hp,?_,?_⟩
  · have setup : (Step.seqList (F:=10) (R:=124) [.read 16 7 0,.read 0 2 1,.clear 6]).exec s =
        some v := by
      simp +decide [Step.seqList,Step.exec,Store.put,node,sp.read lk,tag,sp.read rd.loc,v,
        pinned,Anchors.row,locRow]
    rw [detect,Step.exec,setup,Option.bind_some,Step.exec,one,Option.bind_some,two]
  · intro i m
    rw [rest _ (by omega) (by omega),keep _ (by omega) (by omega)]
    simp [v,Store.put,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 6 by omega]
  rw [flag,bit,used]
  by_cases e : matchesEnd x lo true a.pivot <;> by_cases d : matchesEnd x hi false a.pivot <;>
    simp [e,d,v,Store.put]

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
