module
public import DCH.Unified.Merger.DisjointCore.HitIndex
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.HitBalance
open DisjointCore
open scoped Classical

abbrev Slot := Sum Loc Cut
abbrev Edge := Loc → Loc → Prop

def slots (x : Data) (d : Bool) : Finset Slot :=
  (x.lane d).toFinset.disjSum (x.cuts d).toFinset

def edge (x : Data) (d : Bool) : Slot → Edge
  | .inl v => x.segment d v
  | .inr c => c.edge

def entries (tab : IncidentTable) : Slot → HitSites
  | .inl v => (tab v).hitSites
  | .inr c => c.hitSites

def anyPair : Edge := fun _ _ => True

/-- A numerical check on the repaired index. Both ends of one site count
separately, including when they land on the same edge. -/
def Complete (x : Data) (tab : IncidentTable) : Prop :=
  ∀ d, (hitList (x.archive (!d)) anyPair).length ≤
    ∑ i ∈ slots x d, (entries tab i).read.length

def unitHit (b : BoundRec) (e : Edge) : ℕ := if b.hits e then 1 else 0

theorem add (s : SiteData) (ss : List SiteData) (e : Edge) :
    (hitList (s::ss) e).length =
      unitHit s.lo e + unitHit s.hi e + (hitList ss e).length := by
  simp only [hitList,List.flatMap_cons,List.length_append,List.filterMap_cons,
    List.filterMap_nil,unitHit]
  split_ifs <;> simp

variable {x : Data} {d : Bool} {tab : IncidentTable}

def Unique (x : Data) (d : Bool) : Prop :=
  ∀ i ∈ slots x d, ∀ j ∈ slots x d, ∀ a b, edge x d i a b → edge x d j a b → i = j

theorem total (uniq : Unique x d) (b : BoundRec) :
    (∑ i ∈ slots x d, unitHit b (edge x d i)) ≤ unitHit b anyPair ∧
    (unitHit b anyPair ≤ (∑ i ∈ slots x d, unitHit b (edge x d i)) →
      b.hits anyPair → ∃ i ∈ slots x d, b.hits (edge x d i)) := by
  by_cases found : ∃ i ∈ slots x d, b.hits (edge x d i)
  · refine ⟨?_,fun _ _ => found⟩
    obtain ⟨i,m,k,l,o,a,u,c,v,e⟩ := found
    rw [Finset.sum_eq_single_of_mem i m]
    · have hit : b.hits anyPair := ⟨k,l,o,a,u,c,v,trivial⟩
      simp [unitHit,hit];split <;> decide
    intro j n ne
    apply ite_eq_right
    rintro ⟨_,r,p,f,g,y,z,h⟩
    obtain rfl := Option.some.inj (o.symm.trans p)
    obtain rfl := Option.some.inj (u.symm.trans g)
    obtain rfl := Option.some.inj (v.symm.trans z)
    exact ne (uniq j n i m _ _ h e)
  have zero : (∑ i ∈ slots x d, unitHit b (edge x d i)) = 0 :=
    Finset.sum_eq_zero fun i m => ite_eq_right fun k => found ⟨i,m,k⟩
  rw [zero]
  refine ⟨Nat.zero_le _,fun le hit => ?_⟩
  simp [unitHit,hit] at le

theorem cover (uniq : Unique x d) (ss : List SiteData) :
    (∑ i ∈ slots x d, (hitList ss (edge x d i)).length) ≤ (hitList ss anyPair).length ∧
    ((hitList ss anyPair).length ≤ (∑ i ∈ slots x d, (hitList ss (edge x d i)).length) →
      ∀ s ∈ ss, ∀ b ∈ [s.lo,s.hi], b.hits anyPair → ∃ i ∈ slots x d, b.hits (edge x d i)) := by
  induction ss with
  | nil => simp [hitList]
  | cons s ss ih =>
    obtain ⟨lo,left⟩ := total uniq s.lo
    obtain ⟨hi,right⟩ := total uniq s.hi
    obtain ⟨tail,rest⟩ := ih
    simp only [add,Finset.sum_add_distrib]
    refine ⟨by omega,?_⟩
    intro le z m b n
    rcases List.mem_cons.mp m with rfl|m
    · rcases List.mem_cons.mp n with rfl|n
      · exact left (by omega)
      obtain rfl := List.mem_singleton.mp n
      exact right (by omega)
    exact rest (by omega) z m b n

theorem indexed (hits : HitIndex x tab) (full : Complete x tab) (uniq : Unique x d) :
    ∀ s ∈ x.archive (!d), ∀ b ∈ [s.lo,s.hi], b.hits anyPair →
      ∃ i ∈ slots x d, b.hits (edge x d i) := by
  apply (cover uniq _).2
  apply (full d).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  rintro (v|c) m
  · exact (hits.segment d v (by simpa [slots] using m)).length_eq
  exact (hits.shortcut d c (by simpa [slots] using m)).length_eq

end DCH.Unified.Merger.DisjointCoreBack.HitBalance
