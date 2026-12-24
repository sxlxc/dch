module
public import DCH.Unified.Merger.DisjointCoreWindow.ArchivePorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath

variable {x : Data} {r : ℕ} {h g k : Heap} {base tab : IncidentTable}
  {dead : Finset ℕ} {a b : Lists}

theorem Trail.sub (log : Trail g a h b) : both b ⊆ both a := by
  induction log with
  | start => exact List.Subset.refl _
  | cut _ _ _ ih =>
    intro i m
    obtain ⟨d,n⟩ := member_iff.mp m
    exact ih (member_iff.mpr ⟨d,(List.mem_filter.mp n).1⟩)

theorem Trail.same (log : Trail g a h b) (i : ℕ) (m : i ∉ both a) :
    h.lookup i = g.lookup i := by
  induction log with
  | start => rfl
  | cut prev _ rm ih =>
    rw [excise,updField_lookup_ne _ _ (fun e => m (prev.sub (rm.after _ e))),
      updField_lookup_ne _ _ (fun e => m (prev.sub (rm.before _ e))),ih]

theorem root_out (graph : Graph x r h) : r ∉ both (archives x) := by
  rw [both_eq]
  intro m
  obtain ⟨z,n,e⟩ := List.mem_map.mp m
  exact (List.nodup_cons.mp graph.unique).1 (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨z,n,by rw [← e];simp [SiteData.ids]⟩))

theorem root_live (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead) :
    k.lookup r = some (headerRow x) := by
  have fresh := (List.nodup_cons.mp live.graph.unique).1
  have mem := Finmap.mem_of_lookup_eq_some live.graph.header
  induction log with
  | start =>
    refine (live.placed.keep _ mem ?_).trans live.graph.header
    intro v mv
    have n := List.mem_toFinset.mp mv
    constructor <;> intro eq <;> apply fresh <;>
      simp only [List.mem_append,List.mem_map] <;> grind
  | @add k tab d z o prev m n _ ih =>
    have out (j) (p : j ∈ z.ids) : r ≠ j := fun e => fresh (e.symm ▸
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,p⟩))
    have one := out z.addr (by simp [SiteData.ids])
    have two := out o.addr (by simp [SiteData.ids,n])
    rw [retire,Finmap.lookup_erase_ne two,updField_lookup_ne _ _ (mt Option.some.inj one.symm),
      eraseIndex_keep live.graph (prev.fresh live) (List.mem_filterMap.mpr ⟨z,m,n⟩ : o ∈ owners x)
        k r mem,ih]

def writeHeads (row : Row) (a : Lists) :=
  Function.update (Function.update row 4 (front (a false))) 5 (front (a true))

def start : Step 124 10 := .seqList [.clear 0,.read 31 4 3,.read 31 5 4]
def commit : Step 124 10 := .seq (.write 31 4 3) (.write 31 5 4)
def trim : Step 124 10 := .seq start (.seq (batch sitePorts) commit)

theorem publish {s : State} {f : Heap} {row : Row} (sp : Split s.heap h f)
    (lk : h.lookup r = some row) (cur : s.reg 31 = .ptr r) (hd : heads s a) :
    ∃ t, commit.exec s = some t ∧ t.reg = s.reg ∧
      Split t.heap (h.insert r (writeHeads row a)) f := by
  let t : State := ⟨s.reg,s.heap.insert r (writeHeads row a)⟩
  exact ⟨t,by simp +decide [commit,Step.exec,cur,sp.read lk,hd.2.1,hd.2.2,t,writeHeads],
    rfl,sp.insert (sp.sep _ (Finmap.mem_of_lookup_eq_some lk)) _⟩

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow
