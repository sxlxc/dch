module
public import DCH.Unified.Merger.DisjointCoreCreate.RayNeighbor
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

open Bridge MergerInit MergerInit.Ray SymbolicCreate Anchors
namespace Back

theorem route {vs : List Loc} {c : Slider} (tags : vs.map Loc.point = c.all)
    (ne : vs ≠ []) (p q : Loc) :
    ∃ a, ∃ b : Option Loc, answer p.point q.point c = exitColumn p q a b ∧
      a ∈ vs ∧ (∀ v ∈ b, Consecutive vs a v) ∧
      (b = none → vs.head? = some a ∨ vs.getLast? = some a) := by
  obtain ⟨xs,ys,eq,l,r⟩ := List.map_eq_append_iff.mp tags
  have back : c.back = xs.reverse.map Loc.point := by simp [List.map_reverse,l]
  unfold answer
  rw [back,← r]
  cases e : xs.reverse with
  | nil =>
    have emp : xs = [] := by simpa using e
    subst xs
    cases ys with
    | nil => exact (ne eq).elim
    | cons v ys => exact ⟨v,none,rfl,by simp [eq],by simp,by simp [eq]⟩
  | cons v zs =>
    have cut : vs = zs.reverse ++ v::ys := by
      have same : xs = zs.reverse ++ [v] := by simpa using congrArg List.reverse e
      simp [eq,same]
    have mem : v ∈ vs := by simp [cut]
    cases ys with
    | nil => exact ⟨v,none,rfl,mem,by simp,by simp [cut]⟩
    | cons w ys =>
      refine ⟨v,some w,rfl,mem,?_,by simp⟩
      intro u hu;obtain rfl := Option.some.inj hu
      exact ⟨_,_,cut⟩

variable {x : Data} {I J : Inputs} {d hi : Bool} {t : Params} {s : Mem} {p q : Loc}

theorem retained (pr : Projection x I J t) (src : Sources I x)
    (pair : Consecutive (x.lane d) p q)
    (col : Retain.Col (Origins.book I x d) s.heap (s.reg 1) (.point (endpoint hi p q).point)) :
    ∃ m ∈ greedy none (Ray.stream I d), ∃ a b, m.origin = .point (endpoint hi p q).point ∧
      (if hi then m.left else m.right) = exitColumn p q a b ∧
      a ∈ x.lane (!d) ∧ (∀ v ∈ b, Consecutive (x.lane (!d)) a v) ∧
      (b = none → (x.lane (!d)).head? = some a ∨ (x.lane (!d)).getLast? = some a) ∧
      Reads s.heap (s.reg 1) hi a b := by
  obtain ⟨m,mem,orig,i,r,addr,lk,left,right⟩ := col.2 _ rfl
  obtain ⟨c,all_,eq⟩ := slider src (nodup (sorted pr d)) mem pair orig
  have ne : x.lane (!d) ≠ [] := by
    intro h
    have e := src (!d)
    rw [h] at e
    cases d <;> simp [MergerInit.source,CertRefine.PerturbBridge.west,CertRefine.PerturbBridge.east,wrap] at e
  obtain ⟨a,b,y,u,v,wall⟩ := route all_ ne p q
  have result := eq.trans y
  refine ⟨_,mem,_,_,orig,result,u,v,wall,i,r,addr,lk,?_⟩
  have dif : exitColumn p q a b ≠ m.origin := by
    rw [orig]
    cases b with
    | some _ => simp [exitColumn]
    | none =>
      have sep : Disjoint (J.side d).toFinset (J.side (!d)).toFinset := by
        cases d
        · exact pr.ok.apart
        exact pr.ok.apart.symm
      intro h
      have same := SymX.point.inj h
      have mv : endpoint hi p q ∈ x.lane d := by
        cases hi
        · exact pair.mem.2
        exact pair.mem.1
      rw [← pr.lane,← pr.lane] at sep
      apply Finset.disjoint_left.mp sep (List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Loc.eval t) mv))
      rw [← show a.eval t = (endpoint hi p q).eval t from congrArg (TaggedPoint.eval t) same]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem u)
  have fields : r (if hi then 5 else 7) = Retain.First (Origins.book I x d).C (exitColumn p q a b) ∧
      r (if hi then 6 else 8) = Retain.Second (Origins.book I x d).C (exitColumn p q a b) := by
    rw [← result] at dif ⊢
    cases hi
    · exact right dif
    exact left dif
  have nd := nodup (sorted pr (!d))
  cases b with
  | none => simpa [exitColumn,Retain.First,Retain.Second,Origins.book,Origins.cache_eq nd u,optPtr] using fields
  | some w =>
    have n := (v w rfl).mem.2
    simpa [exitColumn,Retain.First,Retain.Second,Origins.book,Origins.cache_eq nd u,
      Origins.cache_eq nd n,optPtr] using fields

end Back

end DCH.Unified.Merger.DisjointCoreCreate
