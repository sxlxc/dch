module
public import DCH.Unified.Merger.DisjointCoreCreate.ArchiveFinish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Mark

def ends (c : Cut) := [c.left,c.right]
def pending (flag : Bool) : List Cut → List Loc
  | [] => []
  | c::cs => (if flag then [c.right] else ends c) ++ cs.flatMap ends

abbrev Writes := List (Loc × Cut)

/-- Pattern read by a lockstep traversal of locator and shortcut rows. -/
inductive Trace : Bool → List Loc → List Cut → Writes → Prop
  | done (vs) : Trace false vs [] []
  | skip {v vs c cs ws} (ne : v.point ≠ c.left.point)
      (rest : Trace false vs (c::cs) ws) : Trace false (v::vs) (c::cs) ws
  | enter {v vs c cs ws} (eq : v.point = c.left.point) (rest : Trace true vs (c::cs) ws) :
      Trace false (v::vs) (c::cs) ws
  | mark {v vs c cs ws} (ne : v.point ≠ c.right.point)
      (rest : Trace true vs (c::cs) ws) : Trace true (v::vs) (c::cs) ((v,c)::ws)
  | leave {v vs c cs ws} (eq : v.point = c.right.point) (rest : Trace false vs cs ws) :
      Trace true (v::vs) (c::cs) ws

variable {vs : List Loc} {cs : List Cut} {ws : Writes} {flag : Bool}

theorem trace (nd : (vs.map Loc.point).Nodup)
    (sub : ((pending flag cs).map Loc.point).Sublist (vs.map Loc.point)) (end_ : cs = [] → flag = false) :
    ∃ ws, Trace flag vs cs ws := by
  induction vs generalizing flag cs with
  | nil =>
    cases cs with
    | nil => exact ⟨[],end_ rfl ▸ Trace.done _⟩
    | cons c cs => cases flag <;> simp [pending,ends] at sub
  | cons v vs ih =>
    obtain ⟨_,n⟩ := List.nodup_cons.mp nd
    cases cs with
    | nil => exact ⟨[],end_ rfl ▸ Trace.done _⟩
    | cons c cs =>
      cases flag
      · change (c.left.point::c.right.point::(cs.flatMap ends).map Loc.point).Sublist
          (v.point::vs.map Loc.point) at sub
        by_cases h : v.point = c.left.point
        · rw [h] at sub
          obtain ⟨ws,r⟩ := ih (cs:=c::cs) (flag:=true) n (List.cons_sublist_cons.mp sub) (by simp)
          exact ⟨ws,.enter h r⟩
        obtain ⟨ws,r⟩ := ih (cs:=c::cs) (flag:=false) n
          (by exact List.Sublist.of_cons_of_ne (Ne.symm h) sub) (by simp)
        exact ⟨ws,.skip h r⟩
      change (c.right.point::(cs.flatMap ends).map Loc.point).Sublist
        (v.point::vs.map Loc.point) at sub
      by_cases h : v.point = c.right.point
      · rw [h] at sub
        have eq : pending false cs = cs.flatMap ends := by cases cs <;> rfl
        obtain ⟨ws,r⟩ := ih (cs:=cs) (flag:=false) n (by rw [eq];exact List.cons_sublist_cons.mp sub)
          (by simp)
        exact ⟨ws,.leave h r⟩
      obtain ⟨ws,r⟩ := ih (cs:=c::cs) (flag:=true) n
        (by exact List.Sublist.of_cons_of_ne (Ne.symm h) sub) (by simp)
      exact ⟨_,.mark h r⟩

theorem Trace.sub (a : Trace flag vs cs ws) : (ws.map Prod.fst).Sublist vs := by
  induction a with
  | done => exact List.nil_sublist _
  | mark _ _ ih => exact .cons_cons _ ih
  | skip _ _ ih | enter _ _ ih | leave _ _ ih => exact .cons _ ih

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
