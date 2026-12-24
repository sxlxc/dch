module
public import DCH.Unified.Merger.DisjointCore.HitIndex
public import DCH.Unified.Merger.DisjointCore.WriteHits
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Hits
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

open Placement
abbrev Buffer := Loc → List ℕ
def push (a : Buffer) (z : SiteData) (hi : Bool) : Buffer := fun v =>
  a v ++ if (z.endAt hi).hits (fun w _ => w = v) then [z.addr] else []

def table (x : Data) (tab : IncidentTable) (a : Buffer) : IncidentTable :=
  fun v => if v ∈ x.all then {tab v with hitSites := hitArray (a v)} else tab v

variable {v : Loc} {a : Buffer} {z : SiteData} {hi : Bool} {l : Line}

theorem push_skip (off : ¬(z.endAt hi).hits (fun _ _ => True)) : push a z hi = a := by
  funext v
  have no : ¬(z.endAt hi).hits (fun p _ => p = v) := by
    rintro ⟨e,r,t,w,u,q,k,_⟩
    exact off ⟨e,r,t,w,u,q,k,trivial⟩
  simp [push,no]

theorem push_hit (kind : (z.endAt hi).kind = .established) (row : (z.endAt hi).line = some l)
    (one : l.hitA = some v) {w} (two : l.hitB = some w) (a : Buffer) (u : Loc) :
    push a z hi u = a u ++ if v = u then [z.addr] else [] := by
  simp [push,BoundRec.hits,kind,row,one,two]

theorem update (kind : (z.endAt hi).kind = .established) (row : (z.endAt hi).line = some l)
    (one : l.hitA = some v) {w} (two : l.hitB = some w) (mem : v ∈ x.all) :
    table x tab (push a z hi) =
      extend (table x tab a) v {table x tab a v with hitSites := hitArray (a v ++ [z.addr])} := by
  funext u
  by_cases e : u = v
  · subst u
    simp [extend,table,mem,push_hit kind row one two]
  rw [extend,Function.update_of_ne e]
  simp [table,push_hit kind row one two,Ne.symm e]

theorem append (l r : List SiteData) (v : Loc) : log (l++r) v = log l v ++ log r v :=
  List.flatMap_append

theorem snoc (ss : List SiteData) (z : SiteData) :
    push (push (log ss) z false) z true = log (ss ++ [z]) := by
  funext v
  rw [append]
  simp only [push,SiteData.endAt,Bool.false_eq_true,ite_false,ite_true,List.append_assoc]
  unfold log hitList
  simp only [List.flatMap_singleton,List.filterMap_cons,List.filterMap_nil]
  split_ifs <;> simp

theorem packed (m : v ∈ x.all) : (table x tab a v).hitSites = hitArray (a v) := by
  simp [table,m]

theorem empty (blank : ∀ v ∈ x.all, (tab v).hitSites = noHits) : table x tab (log []) = tab := by
  funext v
  by_cases m : v ∈ x.all
  · rw [table,ite_eq_left m,show hitArray (log [] v) = (tab v).hitSites from (blank _ m).symm]
  rw [table,ite_eq_right m]

theorem read_array {us : List ℕ} (h : us.length ≤ 4) : HitSites.read (hitArray us) = us := by
  match us with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
  | _::_::_::_::_::_ => simp at h;omega

theorem indexed (seed : Seed x) (tab : IncidentTable) : HitIndex x (table x tab (log x.both)) := by
  constructor
  · intro d v m
    rw [packed (inAll m),read_array (seed.capacity v (inAll m)),seed.segment d v m]
  intro d c m
  rw [(seed.shortcut d c m).1,HitSites.blank,(seed.shortcut d c m).2]

end DCH.Unified.Merger.DisjointCore.Hits
