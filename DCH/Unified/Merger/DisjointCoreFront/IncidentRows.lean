module
public import DCH.Unified.Merger.DisjointCore.IndexedOwner
public import DCH.Unified.Merger.DisjointCoreFront.DamageBound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore
open DCH.Unified.JoinDelete (optPtr)
open TieBookWrapper (Heap Split)
open scoped Classical

open TieBookWrapper (Row)
open InitLane (Wide)

def addressSet : Word → Finset ℕ
  | .ptr i => {i}
  | _ => ∅

theorem addressSet_opt (u : Option ℕ) : addressSet (optPtr u) = u.toFinset := by
  cases u <;> rfl

structure OwnerSlots (x : Data) (v : Loc) (u : IncidentRec) : Prop where
  left : u.contactLeft.toFinset = (byContact x v false).image OwnerRec.addr
  right : u.contactRight.toFinset = (byContact x v true).image OwnerRec.addr
  before : u.sourceLeft.toFinset = (bySource x v false).image OwnerRec.addr
  after : u.sourceRight.toFinset = (bySource x v true).image OwnerRec.addr

theorem owner_slots_exist {x : Data} {r : ℕ} {h : Heap} {I H u} (g : Graph x r h)
    (l : Logical x I H u) (v : Loc) (a : IncidentRec) :
    ∃ d, OwnerSlots x v d ∧ d.addr = a.addr ∧ d.originLeftSite = a.originLeftSite ∧
      d.originRightSite = a.originRightSite ∧ d.hitSites = a.hitSites := by
  have opt (s : Finset OwnerRec) (hs : s.card ≤ 1) :
      ∃ w : Option ℕ, w.toFinset = s.image OwnerRec.addr := by
    rcases s.eq_empty_or_nonempty with e|⟨o,m⟩
    · exact ⟨none,by simp [e]⟩
    have one : s = {o} := Finset.ext fun p => by
      rw [Finset.mem_singleton]
      exact ⟨fun k => Finset.card_le_one_iff.mp hs k m,fun e => e.symm ▸ m⟩
    exact ⟨some o.addr,by simp [one]⟩
  have dst (d) : (byContact x v d).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q mp mq
    obtain ⟨s,t⟩ := Finset.mem_filter.mp mp
    obtain ⟨f,k⟩ := Finset.mem_filter.mp mq
    exact owner_unique l (List.mem_toFinset.mp s) (List.mem_toFinset.mp f) (t.trans k.symm)
  have src (d) : (bySource x v d).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q mp mq
    obtain ⟨s,t⟩ := Finset.mem_filter.mp mp
    obtain ⟨f,k⟩ := Finset.mem_filter.mp mq
    exact owner_source_unique g l (List.mem_toFinset.mp s) (List.mem_toFinset.mp f) (t.trans k.symm)
  obtain ⟨i,hi⟩ := opt _ (dst false)
  obtain ⟨j,hj⟩ := opt _ (dst true)
  obtain ⟨k,hk⟩ := opt _ (src false)
  obtain ⟨m,hm⟩ := opt _ (src true)
  exact ⟨{a with contactLeft := i, contactRight := j, sourceLeft := k, sourceRight := m},
    ⟨hi,hj,hk,hm⟩,rfl,rfl,rfl,rfl⟩

end DCH.Unified.Merger.DisjointCoreFront
