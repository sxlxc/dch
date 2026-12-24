module
public import DCH.Unified.Merger.DisjointCore.OriginScan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Origins
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical


open Placement DisjointCoreFront

def get (d : IncidentRec) (high : Bool) := if high then d.originLeftSite else d.originRightSite

def Exact (x : Data) (tab : IncidentTable) := ∀ v ∈ x.all, ∀ b i,
  get (tab v) b = some i ↔ ∃ s ∈ x.both, OriginAt s b v ∧ i = s.addr

variable {x : Data} {v : Loc} {z : SiteData} {ss : List SiteData} {high : Bool}
  {tab : IncidentTable}

theorem set (tab : IncidentTable) (z : SiteData) (v : Loc) (high : Bool) :
    get (add tab z v) high = if OriginAt z high v then some z.addr else get (tab v) high := by
  cases high <;> simp only [add,put,extend,IncidentRec.setOrigin,
    SiteData.endAt,get,OriginAt,Bool.false_eq_true,ite_false,ite_true]
  all_goals split_ifs <;> simp_all <;> grind

theorem absent (tab : IncidentTable) (no : ∀ s ∈ ss, ¬OriginAt s high v) :
    get (ss.foldl add tab v) high = get (tab v) high := by
  induction ss generalizing tab with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons,ih _ (fun _ n => no _ (.tail _ n)),set,ite_eq_right (no s List.mem_cons_self)]

theorem found (tab : IncidentTable) (one : Unique high v ss)
    (m : z ∈ ss) (hit : OriginAt z high v) :
    get (ss.foldl add tab v) high = some z.addr := by
  induction ss generalizing tab with
  | nil => contradiction
  | cons s ss ih =>
    rw [List.foldl_cons]
    by_cases n : z ∈ ss
    · exact ih _ (fun _ a b _ c => one _ (.tail _ a) b _ (.tail _ c)) n
    have e := (List.mem_cons.mp m).resolve_right n
    subst s
    have off (w) (q : w ∈ ss) (k : OriginAt w high v) :=
      n (one _ (.tail _ q) k _ List.mem_cons_self hit ▸ q)
    rw [absent _ off,set,ite_eq_left hit]

theorem exact_origins {h r I H u} (graph : Graph x r h) (logic : Logical x I H u)
    (bl : Blank x.all.toFinset tab) :
    Exact x (x.both.foldl add ((owners x).foldl IncidentTable.assign tab)) := by
  intro v n b i
  have old (os : List OwnerRec) (a : IncidentTable) :
      get (os.foldl IncidentTable.assign a v) b = get (a v) b := by
    induction os generalizing a with
    | nil => rfl
    | cons o os ih => rw [List.foldl_cons,ih];rfl
  constructor
  · intro eq
    by_cases yes : ∃ s ∈ x.both, OriginAt s b v
    · obtain ⟨s,m,k⟩ := yes
      rw [found _ (unique graph logic _ _) m k] at eq
      exact ⟨s,m,k,(Option.some.inj eq).symm⟩
    push Not at yes
    rw [absent _ yes,old,bl _ (List.mem_toFinset.mpr n)] at eq
    cases b <;> contradiction
  rintro ⟨s,m,k,rfl⟩
  exact found _ (unique graph logic _ _) m k

theorem other_field (u : IncidentRec) (b : Bool) (w : Option ℕ) (j : Fin 10)
    (l : j ≠ 4) (r : j ≠ 5) :
    incidentRow (u.setOrigin b w) j = incidentRow u j := by
  have eq : incidentRow (u.setOrigin b w) =
      Function.update (incidentRow u) (if b then 4 else 5) (optPtr w) := by
    funext i;cases b <;> fin_cases i <;> rfl
  rw [eq,Function.update_of_ne (show j ≠ (if b then 4 else 5) by split <;> assumption)]

theorem put_other (tab : IncidentTable) (z : SiteData) (b : Bool) (v : Loc) (j : Fin 10)
    (l : j ≠ 4) (r : j ≠ 5) : incidentRow (put tab z b v) j = incidentRow (tab v) j := by
  unfold put
  split
  · by_cases e : v = (z.endAt b).vertex
    · subst v;rw [extend,Function.update_self]
      exact other_field _ _ _ _ l r
    rw [extend,Function.update_of_ne e]
  rfl

theorem other (tab : IncidentTable) (ss : List SiteData) (v : Loc) (j : Fin 10)
    (l : j ≠ 4) (r : j ≠ 5) : incidentRow (ss.foldl add tab v) j = incidentRow (tab v) j := by
  induction ss generalizing tab with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons,ih,add,put_other _ _ _ _ _ l r,put_other _ _ _ _ _ l r]

theorem owners_same (ss : List SiteData) (a : OwnerSlots x v (tab v)) :
    OwnerSlots x v (ss.foldl add tab v) := by
  have same {l r : Option ℕ} (e : optPtr l = optPtr r) : l = r := by
    cases l <;> cases r <;> simp [optPtr] at e ⊢; assumption
  constructor
  · exact (congrArg Option.toFinset (same (other tab ss v 0 (by decide) (by decide)))).trans a.left
  · exact (congrArg Option.toFinset (same (other tab ss v 1 (by decide) (by decide)))).trans a.right
  · exact (congrArg Option.toFinset (same (other tab ss v 2 (by decide) (by decide)))).trans a.before
  exact (congrArg Option.toFinset (same (other tab ss v 3 (by decide) (by decide)))).trans a.after

end DCH.Unified.Merger.DisjointCore.Origins
