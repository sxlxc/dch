module
public import DCH.Unified.Merger.DisjointCoreCreate.Partition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open TieBookWrapper (Split rightRead emptySep)
open DCH.JoinDelete.Physical (Directory)
variable {d : Directory} {I : Inputs} {f h : Heap} {xs ys out : List Loc} {s : Store R_core 10}

theorem partition (p : Pair d I f s xs ys) (a : Hull I xs ys out) :
    Partition (doubly s.heap out) f xs ys := by
  obtain ⟨m,l,r⟩ := p.lanes
  have ready (v : Loc) (mv : v ∈ out) : Ready s.heap v :=
    (List.mem_append.mp (a.subset mv)).elim (l.stream.ready v) (r.stream.ready v)
  have inc : SymbolicCreate.HeapSub m s.heap := by
    obtain ⟨z,g,part,sep,_⟩ := r.storage
    intro i u lk
    rw [part.eq]
    exact rightRead part.sep (rightRead sep lk)
  have built := combine (pieces l inc ready a.simple)
    (pieces r (fun _ _ => id) ready a.simple)
  have fixed : doubly f out = f := by
    apply Finmap.ext_lookup
    intro i
    by_cases n : i ∈ ids out
    · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
      have free := p.fresh _ (List.mem_map_of_mem (a.subset mv))
      rw [Finmap.lookup_eq_none.mpr free,Finmap.lookup_eq_none,← Finmap.mem_keys,
        after_keys,Finmap.mem_keys]
      exact free
    exact doubly_away n
  rwa [fixed] at built

theorem inventory (p : Partition h f xs ys) (out : List Loc) :
    let x := scanned xs ys out
    ∃ z, Split h z f ∧ Inventory z x.bodyIds ∧ children.owns (headerRow x) z := by
  intro x
  obtain ⟨g,k,a,b,part,sg,sk,sa,ig,ik,ia,ib,lg,lk,la,lb⟩ := p.parts
  have count := ig.join (ik.join (ia.join ib sa) sk) sg
  refine ⟨_,part,⟨?_,?_⟩,?_⟩
  · rw [count.keys]
    simp only [x,scanned,Data.bodyIds,Data.ids,Data.all,Data.both,lane,inv,ids,List.tail_cons,
      List.map_append,List.toFinset_append,List.append_nil,List.flatMap_nil,
      Bool.false_eq_true,↓reduceIte]
    ac_rfl
  · rw [count.count]
    simp [x,scanned,Data.bodyIds,Data.ids,Data.all,Data.both,lane,inv,ids];omega
  let z := g ∪ (k ∪ (a ∪ b))
  refine ⟨∅,z,Finmap.empty_union.symm,emptySep _,Chain.nil,
    ∅,z,Finmap.empty_union.symm,emptySep _,Chain.nil,
    ∅,z,Finmap.empty_union.symm,emptySep _,Chain.nil,
    ∅,z,Finmap.empty_union.symm,emptySep _,Chain.nil,
    g,_,rfl,sg,lg,k,_,rfl,sk,lk,a,b,rfl,sa,la,b,∅,Finmap.union_empty.symm,
    rows_disjoint_comm (emptySep _),lb,rfl⟩

theorem real_base {b : Bool} {v : Loc} {j : ℕ} (m : v.point ∈ source I ∅ b)
    (base : v.base = baseOf d v.point) (e : j ∈ v.base) :
    v.point.pt ∈ I.points ∧ j = d.base v.point.pt := by
  have real_ : ∃ p ∈ I.side b, v.point = real ∅ b p := by
    rw [base] at e
    cases b <;> simp only [source,↓reduceIte,Bool.false_eq_true,wrap,List.mem_append,
      List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at m
    all_goals
      rcases m with eq | (eq | (⟨p,mp,eq⟩ | eq)) | eq
      all_goals first | exact ⟨p,mp,eq.symm⟩ | rw [eq] at e;contradiction
  obtain ⟨p,mp,eq⟩ := real_
  rw [base,eq] at e
  rw [eq]
  refine ⟨Tie.side_in mp,?_⟩
  cases b <;> simpa [real,baseOf] using e.symm

theorem bases_owned (p : Pair d I f s xs ys) (dir : DirStored10 d f I.points)
    (dis : h.Disjoint f) : Bases d I (scanned xs ys out) h := by
  obtain ⟨_,l,r⟩ := p.lanes
  refine ⟨?_,dir.2,?_⟩
  · intro p m
    obtain ⟨_,lk,_⟩ := dir.1 p m
    exact fun hit => dis _ (Finmap.mem_keys.mp hit) (Finmap.mem_of_lookup_eq_some lk)
  intro v m j e
  rcases List.mem_append.mp (show v ∈ xs++ys from m) with a|a
  · exact real_base (l.points ▸ List.mem_map_of_mem a) (bases l.rows v a) e
  exact real_base (r.points ▸ List.mem_map_of_mem a) (bases r.rows v a) e

end DCH.Unified.Merger.DisjointCoreCreate
