module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexHits
import Mathlib.Tactic

/-! Every two-ended hit is counted on the opposite lane. This yields completeness of the repaired incidence table. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row)
open DisjointCoreCreate.Incident (Read)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Indexing

variable {M : Layout} {h g k : Heap} {i j n : ℕ} {r : Row} {z : SiteData} {d : Bool}
  {us vs : List Reindex.Update} {ss : List SiteData} {w : Word} {p q : ℕ → List Word}

open HitBalance (Edge edge entries unitHit anyPair)
variable {e : Edge} {x : Data} {l t : Segment} {tab : IncidentTable} {keep : Bool → List SiteData}

def Covered (x : Data) (d : Bool) (ss : List SiteData) :=
  ∀ z ∈ ss, ∀ b ∈ [z.lo,z.hi], b.hits anyPair →
    ∃ s ∈ HitBalance.slots x d, b.hits (edge x d s)

theorem Covered.balance (a : Covered x d ss) :
    (hitList ss anyPair).length ≤
      ∑ i ∈ HitBalance.slots x d, (hitList ss (edge x d i)).length := by
  induction ss with
  | nil => simp [hitList]
  | cons z ss ih =>
    have one (b : BoundRec) (m : b ∈ [z.lo,z.hi]) :
        unitHit b anyPair ≤ ∑ i ∈ HitBalance.slots x d, unitHit b (edge x d i) := by
      by_cases yes : b.hits anyPair
      · obtain ⟨i,mi,hit⟩ := a _ List.mem_cons_self b m yes
        have le := Finset.single_le_sum
          (s:=HitBalance.slots x d) (f:=fun j => unitHit b (edge x d j))
          (fun _ _ => Nat.zero_le _) mi
        simpa only [unitHit,yes,hit,ite_true] using le
      simp [unitHit,yes]
    have low := one z.lo (by simp)
    have high := one z.hi (by simp)
    have tail := ih (fun k mk => a k (.tail _ mk))
    simp only [HitBalance.add,Finset.sum_add_distrib]
    exact Nat.add_le_add (Nat.add_le_add low high) tail

theorem complete (indexed : HitIndex x tab) (all : ∀ d, Covered x d (x.archive (!d))) :
    HitBalance.Complete x tab := by
  intro d
  apply (all d).balance.trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  rintro (v|c) m
  · exact (indexed.segment d v (by simpa [HitBalance.slots] using m)).length_eq.symm
  exact (indexed.shortcut d c (by simpa [HitBalance.slots] using m)).length_eq.symm

theorem direction_hit {b : BoundRec} {l : Line} {v u : Loc}
    (a : Routed M i e b) (m : b.kind = .established)
    (ml : l ∈ b.line) (mu : u ∈ l.hitA) (mv : v ∈ l.hitB) (target : l.route.getD (M.index u) = i) :
    e u v := by
  obtain ⟨q,mq,iff⟩ := a m l ml v mv
  cases Option.some.inj (mu.symm.trans mq)
  exact iff.mp target

theorem Source.covered (a : Source M x h l t keep) (full : Full M x)
    (old : ∀ d, Covered x d (keep (!d))) (left : Pins M h l.fresh) (right : Pins M h t.fresh)
    (d : Bool) : Covered x d (x.archive (!d)) := by
  rw [a.archive]
  intro z mz b mb hit
  rcases List.mem_append.mp mz with m|m
  case inr => exact old d z m b mb hit
  have p : ∀ high, Endpoint M h z high := by split at m;exact right _ m;exact left _ m
  obtain ⟨hi,rfl⟩ : ∃ hi, b = z.endAt hi := by
    rcases List.mem_cons.mp mb with eq|eq
    · exact ⟨false,eq⟩
    exact ⟨true,List.mem_singleton.mp eq⟩
  obtain ⟨kind,line,ml,q,mq,r,mr,_⟩ := hit
  obtain ⟨_,v,mv,dest⟩ := (p hi).ready kind
  cases Option.some.inj (ml.symm.trans mv)
  have active : M.mutable (line.route.getD (M.index q)) := by
    have target := dest.dest (by rw [show line.hitB = some r from mr];rfl)
    cases eq : line.route <;> rw [eq] at target
    · obtain ⟨u,mu,_,_,org⟩ := target
      cases Option.some.inj (mq.symm.trans mu)
      exact org.active
    exact target.2.1
  obtain ⟨d',s,ms,eq⟩ := full _ active
  by_cases yes : d' = d
  · subst d'
    have mem : z ∈ (if d then l.fresh else t.fresh) := by cases d <;> exact m
    exact ⟨s,ms,kind,line,ml,q,mq,r,mr,
      direction_hit (a.routed d s ms z mem hi) kind ml mq mr eq.symm⟩
  have same : d' = !d := by cases d <;> cases d' <;> first | rfl | contradiction
  subst d'
  exact False.elim (direction_hit (a.opposite _ s ms z m hi) kind ml mq mr eq.symm)

theorem Stored.incident {v : Loc} (edge : M.cut (M.index v) = false)
    (read : h.lookup (M.index v) = some (incidentRow (tab v))) :
    Stored M h tab (.inl v) := by
  refine ⟨_,read,?_⟩
  rw [address,fields,ite_eq_right (by simp [edge])]
  intro i;fin_cases i <;> rfl

theorem Stored.cut {c : Cut} {prev tail : Word} (pick : M.cut c.addr = true)
    (read : h.lookup c.addr = some (cutRow c prev tail)) :
    Stored M h tab (.inr c) := by
  refine ⟨_,read,?_⟩
  rw [address,fields,ite_eq_left pick]
  intro i;fin_cases i <;> rfl

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
