module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseGeometry
import Mathlib.Tactic

/-! Pushing a cut onto the shortened doubled list restores both traversals,
including the predecessor backlink of the surviving head. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

theorem extend_backward {ks : List ℕ}
    (old : ArchivePath.Walk h 7 ks) (nd : ks.Nodup)
    (born : ∃ q, g.lookup i = some q ∧ q 7 = .nil)
    (change : ∀ j ∈ ks, ∀ q, h.lookup j = some q →
      ∃ z, g.lookup j = some z ∧ z 7 = if ks.getLast? = some j then .ptr i else q 7) :
    ArchivePath.Walk g 7 (ks ++ [i]) := by
  induction ks with
  | nil => exact ⟨born,trivial⟩
  | cons a ks ih =>
    obtain ⟨⟨q,rd,next⟩,rest⟩ := old
    obtain ⟨z,lk,eq⟩ := change a List.mem_cons_self _ rd
    obtain ⟨no,nd'⟩ := List.nodup_cons.mp nd
    refine ⟨⟨_,lk,?_⟩,ih rest nd' ?_⟩
    · cases ks with
      | nil => simpa [front,optPtr] using eq
      | cons b bs =>
        have ne : (a::b::bs).getLast? ≠ some a := by
          rw [List.getLast?_cons_cons]
          exact fun e => no (List.mem_of_getLast? e)
        rw [eq,ite_eq_right ne,next]
        rfl
    intro j m q rd
    cases ks with
    | nil => contradiction
    | cons b bs => simpa using change j (.tail _ m) _ rd

theorem distinct_list (a : State x root h) (b : Bool) :
    (root :: (x.cuts b).flatMap Cut.ids).Nodup := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp a.unique).2).1).2.1
  rw [List.flatMap_append] at nd
  refine List.nodup_cons.mpr ⟨pool_clear a,?_⟩
  cases b
  · exact (List.nodup_append.mp nd).1
  exact (List.nodup_append.mp nd).2.1

theorem fresh_header (m : Model x h root d l r vs gone cs k c g) :
    g.lookup c.addr = some (pin c l r (cs.map Cut.addr).head?) := by
  obtain ⟨_,sp,blk⟩ := m.out.split
  rw [sp.eq]
  exact TieBookWrapper.rightRead sp.sep blk.header

theorem Model.links (m : Model x h root d l r vs gone cs k c g)
    (a : State x root h) (lane : x.lane d = span pre l vs r tail) (nonempty : vs ≠ [])
    (old : ∀ b, Links h root b (x.cuts b)) (b) :
    Links g root b ((result x d cs c vs).cuts b) := by
  have inc : vs ⊆ x.lane d := by intro v n;simp [lane,span,n]
  have state := m.state a lane nonempty
  refine ⟨distinct_list state b,state.heads b,?_,?_⟩
  all_goals rw [cut_order]
  · by_cases e : d = b
    · subst b
      rw [ite_eq_left rfl,own,List.singleton_append]
      refine ⟨⟨_,fresh_header m,rfl⟩,m.deck.forward.move ?_⟩
      intro i _ q rd
      obtain ⟨z,lk,eq⟩ := m.out.old rd
      exact ⟨_,lk,by rw [eq];cases d <;> simp +decide⟩
    rw [ite_eq_right e,List.nil_append,other e]
    refine (old b).forward.move ?_
    intro i mi q rd
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mi
    have keep := m.removed.outside (pool_disjoint a e mu List.mem_cons_self)
    obtain ⟨_,lk,eq⟩ := m.out.old (keep.trans rd)
    exact ⟨_,lk,by rw [eq];cases d <;> simp +decide⟩
  by_cases e : d = b
  · subst b
    rw [ite_eq_left rfl,own,List.singleton_append,List.reverse_cons]
    have nd := List.nodup_reverse.mpr (List.nodup_cons.mp m.deck.unique).2
    refine extend_backward m.deck.backward nd ⟨_,fresh_header m,rfl⟩ ?_
    intro i mi q rd
    have n := (Cut.addr_sub cs).subset (List.mem_reverse.mp mi)
    have nr : root ≠ i := fun eq => (List.nodup_cons.mp m.deck.distinct).1 (eq.symm ▸ n)
    have off : i ∉ vs.map Loc.addr := by
      intro hit
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
      obtain ⟨u,mu,key⟩ := List.mem_flatMap.mp n
      have orig := m.removed.order.subset (List.mem_append_right _ mu)
      exact (off_addr (b:=d) a (inc mv)).1 (.tail _
        (List.mem_flatMap.mpr ⟨_,orig,key⟩))
    obtain ⟨_,lk,eq⟩ := m.out.old rd
    exact ⟨_,lk,by simp [eq,nr,off]⟩
  rw [ite_eq_right e,List.nil_append,other e]
  refine (old b).backward.move ?_
  intro i mi q rd
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mi)
  have clear := pool_disjoint a e mu List.mem_cons_self
  have keep := m.removed.outside clear
  have off : u.addr ∉ vs.map Loc.addr := by
    intro hit
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp hit
    exact (off_addr (b:=b) a (inc mv)).1 (.tail _
      (List.mem_flatMap.mpr ⟨_,mu,eq.symm ▸ List.mem_cons_self⟩))
  have top : (cs.map Cut.addr).head? ≠ some u.addr := by
    intro eq
    obtain ⟨w,mw,addr⟩ := List.mem_map.mp (List.mem_of_head? eq)
    exact clear (.tail _ (List.mem_flatMap.mpr ⟨_,m.removed.order.subset
      (List.mem_append_right _ mw),addr ▸ List.mem_cons_self⟩))
  exact ⟨q,m.out.keep (keep.trans rd)
    (fun eq => clear (List.mem_cons.mpr (.inl eq.symm))) top off,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
