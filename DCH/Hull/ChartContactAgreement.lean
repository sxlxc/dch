module

public import DCH.Incremental.Contact
public import DCH.Incremental.BatchEdit
import Mathlib.Tactic

/-! A physical edit need only maintain an incremental chain for its live
set. Even if rotations and rebuilds give a different red-black tree from
the functional execution, the candidate used to route an infeasible query
is identical and its path length varies by at most a constant factor. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.Rep
open RBTree RBNode Merger
open scoped Classical

variable {T U : Tree} {S : Finset Point}

private theorem keys_eq (rep : Rep T S) :
    keys T = (vertexFinset S).image Prod.fst := by
  ext x
  rw [mem_keys,Finset.mem_image]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v.point,by simpa using (rep.valid v hv).vertex,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨v,hv,rfl⟩ := rep.complete p (by simpa using hp)
    exact ⟨v,hv,rfl⟩

private theorem shortest {c n} (bal : T.Balanced c n) (test : Neighbors → Bool) :
    n ≤ (boundary true test T).2 := by
  induction bal with
  | nil => exact Nat.zero_le _
  | @red _ _ _ v _ _ il ir | @black _ _ _ _ _ v _ _ il ir =>
    cases b : test v <;> simp [boundary,b] <;> omega

/-- Compare actual path clocks, including the terminal record. The modeled
tree's shortest search bounds the depth of any other balanced realization. -/
theorem contact_time_compare (rep : Rep T S) (model : Rep U S) (q : Point) :
    (contact T q).time ≤ 4*(contact U q).time := by
  have equal : T.size=U.size := by
    rw [←card_keys rep.wf,←card_keys model.wf,keys_eq rep,keys_eq model]
  have upper := rep.wf.depth_bound
  rw [equal] at upper
  obtain ⟨c,n,bal⟩ := model.wf.out.2
  have log : (U.size+1).log2 ≤ U.depth := by
    rw [Nat.log2_eq_log_two]
    calc
      _ ≤ Nat.log 2 (2^U.depth) := Nat.log_mono_right U.size_lt_depth
      _ = U.depth := Nat.log_pow (by decide) _
  have depth := bal.depth_le.trans (depthUB_le ..)
  have path := shortest bal (keep true q)
  have bound := boundary_cost true (keep true q) T
  change (boundary true (keep true q) T).2 + 1 ≤ 4*((boundary true (keep true q) U).2+1)
  omega

private def Eligible (S : Finset Point) (q p : Point) :=
  p ∈ upperVertices S ∧ p.1 < q.1 ∧ p∈upperVertices (insert q S : Finset Point)

private theorem eligible_iff (rep : Rep T S) (q : Point) {v : Neighbors} (hv : v∈T) :
    keep true q v = true ↔ Eligible S q v.point := by
  by_cases h : key v < q.1
  · have ne : q ≠ v.point := fun e => h.ne (congrArg Prod.fst e.symm)
    simp [Eligible,keep,(rep.valid _ hv).vertex,(rep.valid _ hv).withSingleton_of_ne q ne,key] at h ⊢
    intro _;simp [h]
  · simpa [Eligible,keep,h] using (show ¬ (v.point∈upperVertices S ∧ v.point.1<q.1 ∧
      v.point∈upperVertices (insert q S : Finset Point)) from fun e => h e.2.1)

private theorem maximum (rep : Rep T S) (q : Point) :
    (∀z∈(contact T q).ret, Eligible S q z) ∧
    ∀p,Eligible S q p → ∃z∈(contact T q).ret, p.1 ≤ z.1 := by
  have best : Best true (keep true q) T (boundary true (keep true q) T).1 := by
    apply boundary_spec rep.wf.out.1
    intro a ha b hb lt ok
    obtain ⟨_,bx,survives⟩ := (eligible_iff rep q hb).mp ok
    exact (eligible_iff rep q ha).mpr ⟨(rep.valid a ha).vertex,lt.trans bx,
      surviving_left (rep.valid a ha).vertex survives lt bx⟩
  constructor
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hz
    obtain ⟨mem,yes⟩ := best.1 _ hv
    exact (eligible_iff rep q mem).mp yes
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := rep.complete _ hp.1
    obtain ⟨z,hz,le⟩ := best.2 v hv ((eligible_iff rep q hv).mpr hp)
    exact ⟨z.point,by simp [contact,Option.mem_def,Option.mem_def.mp hz],le⟩

/-- Query routing agrees on all probes, even when the query line is below
the envelope nowhere. -/
theorem contact_agrees (rep : Rep T S) (model : Rep U S) (q : Point) :
    (contact T q).ret = (contact U q).ret := by
  obtain ⟨valid,maxT⟩ := maximum rep q
  obtain ⟨valid',maxU⟩ := maximum model q
  cases left : (contact T q).ret with
  | none =>
    cases right : (contact U q).ret with
    | none => rfl
    | some b =>
      obtain ⟨_,hit,_⟩ := maxT _ (valid' b (Option.mem_def.mpr right))
      simp [left] at hit
  | some a =>
    have ea := valid a (Option.mem_def.mpr left)
    obtain ⟨b,hit,le⟩ := maxU a ea
    have eb := valid' b hit
    obtain ⟨c,seen,ge⟩ := maxT b eb
    have eq := Option.some.inj ((Option.mem_def.mp seen).symm.trans left)
    subst c
    rw [Option.mem_def.mp hit,upperVertex_x_injective ea.1 eb.1 (le.antisymm ge)]

end DCH.Incremental.Rep
