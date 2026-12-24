module

public import DCH.IntervalTree.IncidenceMove
public import DCH.IntervalTree.AddressUpdate
import Mathlib.Tactic

/-! Actual, canonical and settled membership are maintained by local
link edits. A third intrusive list is a constant-space-per-line
implementation of the settled counter, so density tests read two words. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Registry
open Incidence Cslib.Algorithms.Lean BTree.Addressed

structure State where
  actual : Fields
  canonical : Fields
  settled : Fields

def empty : State := ⟨Incidence.empty,Incidence.empty,Incidence.empty⟩

def agree (a c : Option ℕ) : Option ℕ := if a=c then a else none

def State.Valid (s : State) := (∃ book, Rep s.actual book) ∧ (∃ book, Rep s.canonical book) ∧
  (∃ book, Rep s.settled book) ∧ ∀ i, s.settled.owner i = agree (s.actual.owner i) (s.canonical.owner i)

theorem empty_valid : empty.Valid :=
  ⟨⟨_,empty_rep⟩,⟨_,empty_rep⟩,⟨_,empty_rep⟩,fun _ => rfl⟩

inductive Field | actual | canonical

def edit (w : Field) (s : State) (i : ℕ) (next : Option ℕ) : TimeM ℕ State :=
  match w with
  | .actual =>
    let a := retarget s.actual i next
    let settled := retarget s.settled i (agree next (s.canonical.owner i))
    ⟨⟨a.ret,s.canonical,settled.ret⟩,a.time+settled.time+4⟩
  | .canonical =>
    let h := retarget s.canonical i next
    let settled := retarget s.settled i (agree (s.actual.owner i) next)
    ⟨⟨s.actual,h.ret,settled.ret⟩,h.time+settled.time+4⟩

theorem edit_ok (w : Field) (s : State) (vs : s.Valid) (i : ℕ) (next : Option ℕ) :
    let out := edit w s i next
    out.ret.Valid ∧ out.time ≤ 44 ∧
      match w with
      | .actual => out.ret.actual.owner = Function.update s.actual.owner i next ∧ out.ret.canonical=s.canonical
      | .canonical => out.ret.canonical.owner = Function.update s.canonical.owner i next ∧ out.ret.actual=s.actual := by
  obtain ⟨⟨a,va⟩,⟨c,vc⟩,⟨z,vz⟩,same⟩ := vs
  cases w with
  | actual =>
    have ⟨aok,changed,price⟩ := retarget_ok va i next
    have ⟨zok,settled,reg⟩ := retarget_ok vz i (agree next (s.canonical.owner i))
    refine ⟨⟨⟨_,aok⟩,⟨_,vc⟩,⟨_,zok⟩,?_⟩,by change _+_+4 ≤ 44; omega,changed,rfl⟩
    intro j; change (retarget s.settled i _).ret.owner j = agree ((retarget s.actual i next).ret.owner j) _
    rw [settled,changed]; by_cases e : j=i <;> simp [e,same,edit]
  | canonical =>
    have ⟨cok,changed,price⟩ := retarget_ok vc i next
    have ⟨zok,settled,reg⟩ := retarget_ok vz i (agree (s.actual.owner i) next)
    refine ⟨⟨⟨_,va⟩,⟨_,cok⟩,⟨_,zok⟩,?_⟩,by change _+_+4 ≤ 44; omega,changed,rfl⟩
    intro j; change (retarget s.settled i _).ret.owner j = agree _ ((retarget s.canonical i next).ret.owner j)
    rw [settled,changed]; by_cases e : j=i <;> simp [e,same,edit]

def State.dirty (s : State) (u : ℕ) := 2*s.settled.count u < s.actual.count u

theorem counts {s : State} (vs : s.Valid) (u : ℕ) :
    let xs := (enumerate s.actual u).ret
    xs.Nodup ∧ xs.length = s.actual.count u ∧
      (∀ i, i ∈ xs ↔ s.actual.owner i=some u) ∧
      (xs.filter (fun i => s.canonical.owner i == some u)).length = s.settled.count u := by
  obtain ⟨⟨a,va⟩,_,⟨z,vz⟩,same⟩ := vs
  rw [(enumerate_ok va u).1]
  refine ⟨va.unique u,(va.size u).symm,fun i => (va.owns i u).symm,?_⟩
  rw [vz.size,←List.toFinset_card_of_nodup ((va.unique u).filter _),←List.toFinset_card_of_nodup (vz.unique u)]
  congr 1
  ext i
  simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq,←va.owns,←vz.owns,same]
  cases a : s.actual.owner i <;> cases c : s.canonical.owner i <;> simp [agree]; grind

def setHomes (s : State) (dest : ℕ → Option ℕ) : List ℕ → TimeM ℕ State
  | [] => ⟨s,1⟩
  | i::is =>
    let one := edit .canonical s i (dest i)
    let rest := setHomes one.ret dest is
    ⟨rest.ret,one.time+rest.time+2⟩

theorem setHomes_ok (s : State) (vs : s.Valid) (dest : ℕ → Option ℕ) (xs : List ℕ) :
    let out := setHomes s dest xs
    out.ret.Valid ∧ out.ret.actual=s.actual ∧ (∀ i, out.ret.canonical.owner i = if i ∈ xs then dest i else s.canonical.owner i) ∧
      out.time ≤ 46*xs.length+1 := by
  induction xs generalizing s with
  | nil => exact ⟨vs,rfl,by simp [setHomes],le_rfl⟩
  | cons i xs ih =>
    obtain ⟨one,cost,change,actual⟩ := edit_ok .canonical s vs i (dest i)
    obtain ⟨tail,field,owners,work⟩ := ih _ one
    refine ⟨tail,field.trans actual,?_,?_⟩
    · intro j; change (setHomes (edit .canonical s i (dest i)).ret dest xs).ret.canonical.owner j = _
      rw [owners,change]; by_cases eq : j=i <;> by_cases inTail : j ∈ xs <;> simp [eq,inTail]
    · change _+_+2 ≤ 46*(xs.length+1)+1; omega

def splitHomes (s : State) (e : Event) (bounds : ℕ → ℝ × ℝ) : TimeM ℕ State :=
  let members := enumerate s.canonical e.old
  let out := setHomes s (fun i => some (e.dest (bounds i).1 (bounds i).2)) members.ret
  ⟨out.ret,members.time+out.time+2*members.ret.length+2⟩

theorem splitHomes_ok (s : State) (vs : s.Valid) (e : Event) (bounds : ℕ → ℝ × ℝ) :
    let out := splitHomes s e bounds
    out.ret.Valid ∧ out.ret.actual=s.actual ∧
      (∀ i, out.ret.canonical.owner i = (s.canonical.owner i).map (e.apply (bounds i).1 (bounds i).2)) ∧
      out.time ≤ 50*s.canonical.count e.old+4 := by
  obtain ⟨book,rep⟩ := vs.2.1
  have ⟨en,cost⟩ := enumerate_ok rep e.old
  let f := fun i => some (e.dest (bounds i).1 (bounds i).2)
  obtain ⟨ok,field,change,price⟩ := setHomes_ok s vs f (enumerate s.canonical e.old).ret
  refine ⟨ok,field,?_,?_⟩
  · intro i; change (setHomes s f _).ret.canonical.owner i = _
    rw [change i,en]
    simp only [←rep.owns]
    cases c : s.canonical.owner i with
    | none => simp
    | some n => by_cases eq : n=e.old <;> simp [eq,Event.apply,f]
  · change (enumerate s.canonical e.old).time+(setHomes s f _).time+2*(_)+2 ≤ _
    rw [rep.size,en,cost]; rw [en] at price; omega

end DCH.IntervalTree.Registry
