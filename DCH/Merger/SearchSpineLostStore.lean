module

public import DCH.Merger.SearchSpineIncidenceRows
public import DCH.Merger.LostEqualityWindows
import Mathlib.Tactic

/-! A pair of fields on each source vertex. Writes name the
interleaved station at the crossing, including the header. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
variable {α β : EdgeEquality T S K} {e f : EdgeEquality S T H} {g : Store}
  {i j : SiteEnd S T H}

open Physical.PaperReplace.EqualityIndex LostEquality
variable {face other : EndRow}

variable {fields : Ref → EndRow} {ptr : Ref} {right : Bool} {terminal : Point}
local notation "hits_" => LostEquality.Entry Links.Ref

abbrev LostStore := Point × Bool → Option Ref
abbrev Jobs := List (LostEquality.Entry Ref)
def freshStore : LostStore := fun _ => none

def Matches (reg : LostStore) (xs : Jobs) :=
  ∀v : hits_,reg v.key=some v.contact ↔ v∈xs

def Unique (xs : Jobs) := (xs.map LostEquality.Entry.key).Nodup

theorem unique_refs {b : Point} (valid : FaceIndex fields b S T H)
    (ss : Sites table u w) :
    Unique ((LostEquality.rows (indexedFaces fields b) ss).map (pointRef b)) := by
  rw [Unique,List.map_map]
  exact unique_keys _ valid ss

theorem registered_once (live : Resident g ss rev) (geo : Exchange.Geometry S T H K)
    (faces : FaceIndex fields w.point S T H) : Unique ((held rev).flatMap (hits g fields)) := by
  rw [←(read_hits ..).1,live.entries geo faces]
  exact unique_refs faces _

variable {reg : LostStore} {us vs ws : Jobs} {v₁ v₂ : hits_}

theorem Matches.perm (ok : Matches reg us) (perm : us.Perm vs) : Matches reg vs :=
  fun x => (ok x).trans perm.mem_iff

theorem Unique.perm (ok : Unique us) (perm : us.Perm vs) : Unique vs :=
  (perm.map _).nodup_iff.mp ok

theorem Unique.fresh (ok : Unique (v₁::us)) (mem : v₂∈us) : v₁.key≠v₂.key :=
  fun eq => (List.nodup_cons.mp ok).1 (eq.symm ▸ List.mem_map_of_mem mem)

theorem same_entry (key : v₁.key=v₂.key) (ptr : v₁.contact=v₂.contact) : v₁=v₂ := by
  cases v₁; cases v₂
  simp only [LostEquality.Entry.key,Prod.mk.injEq] at key
  exact LostEquality.Entry.mk.injEq .. |>.mpr ⟨key.1,key.2,ptr⟩

theorem Matches.insert (ok : Matches reg us) (one : Unique (v₁::us)) :
    Matches (Function.update reg v₁.key (some v₁.contact)) (v₁::us) := by
  intro x
  rw [List.mem_cons]
  by_cases equal : x.key=v₁.key
  · rw [equal,Function.update_self,Option.some.injEq]
    exact ⟨fun h => .inl (same_entry equal h.symm),fun h => by
      rw [h.resolve_right (fun m => one.fresh m equal.symm)]⟩
  · rw [Function.update_of_ne equal,ok,or_iff_right (show x≠v₁ from fun e => equal (e ▸ rfl))]

theorem Matches.remove (ok : Matches reg (v₁::us)) (one : Unique (v₁::us)) :
    Matches (Function.update reg v₁.key none) us := by
  intro x
  by_cases equal : x.key=v₁.key
  · rw [equal,Function.update_self]
    exact iff_of_false (by simp) (fun m => one.fresh m equal.symm)
  · rw [Function.update_of_ne equal,ok,List.mem_cons,or_iff_right (show x≠v₁ from fun e => equal (e ▸ rfl))]

def writeHits (add : Bool) (reg : LostStore) : Jobs → TimeM ℕ LostStore
  | [] => do TimeM.tick 1; pure reg
  | v::tail => do
    TimeM.tick 8
    let out ← writeHits add reg tail
    pure (Function.update out v.key (if add then some v.contact else none))

theorem write_cost (add : Bool) (reg : LostStore) (us : Jobs) :
    (writeHits add reg us).time=8*us.length+1 := by
  induction us with
  | nil => rfl
  | cons v tail ih =>
    simp only [writeHits,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons,ih]
    omega

theorem put_all (ok : Matches reg vs) (one : Unique (us++vs)) :
    Matches (writeHits true reg us).ret (us++vs) := by
  induction us with
  | nil => exact ok
  | cons v tail ih =>
    rw [List.cons_append] at one ⊢
    exact (ih (List.nodup_cons.mp one).2).insert one

theorem clear_all (ok : Matches reg (us++vs)) (one : Unique (us++vs)) :
    Matches (writeHits false reg us).ret vs := by
  induction us generalizing vs with
  | nil => exact ok
  | cons v tail ih =>
    have perm : ((v::tail)++vs).Perm (tail++(v::vs)) := List.perm_middle.symm
    have unique := one.perm perm
    apply (ih (ok.perm perm) unique).remove
    rw [Unique,List.map_append] at unique
    exact (List.nodup_append.mp unique).2.1

end Spine
end DCH.Merger.ReversePatch
