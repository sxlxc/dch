module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Paths
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Aligned
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp DisjointCoreTwoPhase.Scan
namespace Direct
variable {x : Data} {h : Heap} {b back : Bool} {vs : List TaggedPoint}

theorem first_on {xs lane : List Loc} (sub : xs ⊆ lane) : On lane (first xs) := by
  cases xs with
  | nil => exact .inl rfl
  | cons a xs => exact .inr ⟨a,sub List.mem_cons_self,rfl⟩

theorem last_on {xs lane : List Loc} (sub : xs ⊆ lane) : On lane (last xs) := by
  rw [last,List.getLast?_map]
  cases e : xs.getLast? with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a,sub (List.mem_of_getLast? e),rfl⟩

theorem Live.fields (live : Live x h b) {v : Loc} (m : v ∈ x.lane b)
    {r : TieBookWrapper.Row} (lk : h.lookup v.addr = some r) :
    On (x.lane b) (r 1) ∧ On (x.lane b) (r 3) ∧ r 2 = .ptr v.cache ∧
    r 7 = DCH.Unified.JoinDelete.optPtr v.shortcut := by
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem m
  obtain ⟨_,rd,n,p,a,o,_⟩ := live.row eq
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  rw [n,a]
  exact ⟨first_on (by rw [eq];intro i hi;simp [hi]),last_on (by rw [eq];simp),p,o⟩

/-- The approach guard rules out starting at a bare end with no incident
edge. All cache, cut and neighbor lookups follow from the live lane. -/
theorem Live.scan {τ : Params} (live : Live x h b)
    (sorted : (x.lane b).Pairwise (Before τ))
    (valid : ∀ c ∈ x.cuts b, Before τ c.left c.right)
    (guard : ∀ v ∈ x.lane b, ∀ r, h.lookup v.addr = some r → r 7 = .nil → v.point ∈ vs →
      r (if back then 1 else 3) ≠ .nil) : Scan.Lane τ h back vs (x.lane b) := by
  refine ⟨?_,fun v m _ lk => (live.fields m lk).2.2.1,live.cache,?_,?_,?_⟩
  · intro v m r lk
    obtain ⟨l,r',_⟩ := live.fields m lk
    cases back
    · exact l
    exact r'
  · intro v m r lk
    rw [(live.fields m lk).2.2.2]
    cases v.shortcut <;> simp [DCH.Unified.JoinDelete.optPtr]
  · intro v m r lk plain mem
    obtain ⟨xs,ys,eq⟩ := List.append_of_mem m
    obtain ⟨_,read,n,_,a,_⟩ := live.row eq
    obtain rfl := Option.some.inj (lk.symm.trans read)
    have ne := guard v m r lk plain mem
    rw [eq,List.pairwise_append] at sorted
    have found : ∃ y ∈ x.lane b, r (if back then 1 else 3) = .ptr y.addr ∧
        (if back then Before τ v y else Before τ y v) := by
      cases back
      · obtain ⟨y,hy,pos⟩ := (last_on (xs:=xs) (List.Subset.refl _)).resolve_left
          (fun e => ne (a.trans e))
        exact ⟨y,by simp [eq,hy],a.trans pos,sorted.2.2 y hy v List.mem_cons_self⟩
      obtain ⟨y,hy,pos⟩ := (first_on (xs:=ys) (List.Subset.refl _)).resolve_left
        (fun e => ne (n.trans e))
      exact ⟨y,by simp [eq,hy],n.trans pos,(List.pairwise_cons.mp sorted.2.1).1 y hy⟩
    obtain ⟨y,hy,pos,ord⟩ := found
    obtain ⟨_,_,ey⟩ := List.append_of_mem hy
    obtain ⟨row,rd,_⟩ := live.row ey
    exact ⟨y,hy,pos,ord,row,rd⟩
  intro v m r lk i owner
  have e := (live.fields m lk).2.2.2.symm.trans owner
  have ptr : v.shortcut = some i := by
    cases a : v.shortcut <;> simp [a,DCH.Unified.JoinDelete.optPtr] at e ⊢
    exact e
  obtain ⟨c,mc,eq⟩ := live.owner v m i ptr
  obtain ⟨before,w,rd⟩ := live.cut _ mc
  obtain ⟨l,u⟩ := live.definitions _ mc
  exact ⟨_,before,w,eq.symm,rd,Cut.tagged l,Cut.tagged u,valid _ mc⟩

theorem Live.covered {τ : Params} {J : Inputs} (live : Live x h b) (dir : Direction τ J x b)
    {v : Loc} (m : v ∈ x.lane b) {r : TieBookWrapper.Row} (lk : h.lookup v.addr = some r)
    {c : Cut} (mc : c ∈ x.cuts b) :
    r 7 = .ptr c.addr ↔ ∃ k, c.symbolic.evalOption τ = some k ∧ k.height (v.eval τ).1 < (v.eval τ).2 := by
  rw [← dir.owners v m c mc,(live.fields m lk).2.2.2]
  cases v.shortcut <;> simp [DCH.Unified.JoinDelete.optPtr]

end Direct
end DCH.Unified.Merger.DisjointCoreTwoPhase
