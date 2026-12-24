module
public import DCH.Unified.Merger.DisjointCore.OriginExact
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical


/-- A wall has no second endpoint. Only a two-ended descriptor contributes
a reverse link. Repeated site addresses count separately for the two ends. -/
def BoundRec.hits (b : BoundRec) (edge : Loc → Loc → Prop) : Prop :=
  b.kind = .established ∧ ∃ l ∈ b.line, ∃ a ∈ l.hitA, ∃ w ∈ l.hitB, edge a w

def hitList (ss : List SiteData) (edge : Loc → Loc → Prop) : List ℕ :=
  ss.flatMap fun z => [z.lo,z.hi].filterMap fun b =>
    if b.hits edge then some z.addr else none

def HitSites.read (hs : HitSites) := (List.ofFn hs).filterMap id

def Cut.edge (c : Cut) (a b : Loc) := a = c.left ∧ b = c.right

structure HitIndex (x : Data) (tab : IncidentTable) : Prop where
  segment : ∀ d, ∀ v ∈ x.lane d,
    (tab v).hitSites.read.Perm (hitList (x.archive (!d)) (x.segment d v))
  shortcut : ∀ d, ∀ c ∈ x.cuts d,
    c.hitSites.read.Perm (hitList (x.archive (!d)) c.edge)

variable {x : Data} {tab : IncidentTable}

theorem mem_hitList {ss : List SiteData} {edge : Loc → Loc → Prop} {i : ℕ} :
    i ∈ hitList ss edge ↔ ∃ z ∈ ss, i = z.addr ∧ (z.lo.hits edge ∨ z.hi.hits edge) := by
  simp only [hitList,List.mem_flatMap,List.mem_filterMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨z,m,b,n,e⟩
    split at e
    · rename_i p
      exact ⟨z,m,(Option.some.inj e).symm,n.elim (fun l => .inl (l ▸ p)) (fun r => .inr (r ▸ p))⟩
    contradiction
  rintro ⟨z,m,rfl,l|r⟩
  · exact ⟨_,m,_,.inl rfl,ite_eq_left l⟩
  exact ⟨_,m,_,.inr rfl,ite_eq_left r⟩

theorem HitSites.blank : HitSites.read noHits = [] := rfl

theorem blank_after_origins (bl : Placement.Blank x.all.toFinset tab) (v : Loc) (m : v ∈ x.all) :
    (x.both.foldl Origins.add
      ((DisjointCoreFront.owners x).foldl IncidentTable.assign tab) v).hitSites = noHits := by
  have preserve (ss : List SiteData) (v : Loc) (t : IncidentTable) :
      (ss.foldl Origins.add t v).hitSites = (t v).hitSites := by
    have step (u : IncidentTable) (z : SiteData) (b : Bool) :
        (Origins.put u z b v).hitSites = (u v).hitSites := by
      unfold Origins.put
      split
      · unfold Placement.extend
        rw [Function.update_apply]
        split
        · subst v;cases b <;> rfl
        rfl
      rfl
    induction ss generalizing t with
    | nil => rfl
    | cons z ss ih => rw [List.foldl_cons,ih,Origins.add,step,step]
  have same (os : List OwnerRec) (v : Loc) (t : IncidentTable) :
      (os.foldl IncidentTable.assign t v).hitSites = (t v).hitSites := by
    induction os generalizing t with
    | nil => rfl
    | cons o os ih => rw [List.foldl_cons,ih];rfl
  rw [preserve,same,bl v (List.mem_toFinset.mpr m)]
  rfl

namespace Hits

def log (ss : List SiteData) (v : Loc) := hitList ss (fun a _ => a = v)

structure Seed (x : Data) : Prop where
  initial : x.presentation = none
  present : ∀ z ∈ x.both, ∀ hi, (z.endAt hi).kind = .established →
    ∃ l ∈ (z.endAt hi).line, l.hitA.isSome ∧ ∀ v ∈ l.hitA, v ∈ x.all
  capacity : ∀ v ∈ x.all, (log x.both v).length ≤ 4
  segment : ∀ d, ∀ v ∈ x.lane d, log x.both v = hitList (x.archive (!d)) (x.segment d v)
  shortcut : ∀ d, ∀ c ∈ x.cuts d, c.hitSites = noHits ∧ hitList (x.archive (!d)) c.edge = []

end Hits
end DCH.Unified.Merger.DisjointCore
