module

public import DCH.IntervalTree.Resident
import Mathlib.Tactic

/-! A chunk installation searches once for its canonical bucket and
executes a single local transaction there. All directory nodes off this
path remain shared by the new state. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean
open scoped Classical
variable {ν : Type*} {H : Type}

def Layout.names : Layout ν → List ν
  | .stop => []
  | .slot u t => u::t.names
  | .cut _ l r => l.names++r.names

def Layout.resident (h : ν → H) : Layout ν → Resident H
  | .stop => .stop
  | .slot u t => .slot (h u) (t.resident h)
  | .cut k l r => .cut k (l.resident h) (r.resident h)

theorem Layout.resident_congr (t : Layout ν) {a b : ν → H} (eq : ∀ u ∈ t.names, a u = b u) :
    t.resident a = t.resident b := by
  induction t with
  | stop => rfl
  | slot k s ih =>
    change Resident.slot (a k) _ = .slot (b k) _
    rw [eq _ List.mem_cons_self,ih (fun u hu => eq _ (List.mem_cons_of_mem _ hu))]
  | cut k l r il ir =>
    change Resident.cut k _ _ = .cut k _ _
    rw [il (fun u hu => eq _ (List.mem_append_left _ hu)),ir (fun u hu => eq _ (List.mem_append_right _ hu))]

theorem Layout.home_mem (t : Layout ν) (I : Range) {u : ν} (home : (t.canonical I).ret = some u) : u ∈ t.names := by
  have used := Route.canonical_used _ _ home
  clear home
  induction t with
  | stop => contradiction
  | slot k s ih =>
    rcases used with rfl|below
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih below)
  | cut k l r il ir => exact List.mem_append.mpr (used.imp il ir)

namespace Resident
def edit (I : Range) (f : H → TimeM ℕ H) : Resident H → TimeM ℕ (Option (Resident H))
  | .stop => ⟨none,1⟩
  | .slot h t =>
    let z := edit I f t
    match z.ret with
    | none => let v := f h; ⟨some (.slot v.ret t),z.time+v.time+2⟩
    | some t' => ⟨some (.slot h t'),z.time+2⟩
  | .cut k l r =>
    if I.hi < k then
      let z := edit I f l
      ⟨z.ret.map (fun l' => .cut k l' r),z.time+2⟩
    else if (k : EReal) < I.lo then
      let z := edit I f r
      ⟨z.ret.map (fun r' => .cut k l r'),z.time+3⟩
    else ⟨none,2⟩

theorem edit_spec [DecidableEq ν] (t : Layout ν) (unique : t.names.Nodup) (h : ν → H)
    (I : Range) (f : H → TimeM ℕ H) :
    let home := (t.canonical I).ret
    let z := (t.resident h).edit I f
    z.ret = home.map (fun u => t.resident (Function.update h u (f (h u)).ret)) ∧
      z.time ≤ 3*t.depth+1+(home.elim 0 fun u => (f (h u)).time) := by
  induction t with
  | stop => exact ⟨rfl,le_rfl⟩
  | slot k t ih =>
    obtain ⟨diff,sub⟩ := List.nodup_cons.mp unique
    have ⟨state,time⟩ := ih sub
    cases home : (t.canonical I).ret with
    | none =>
      have empty : (edit I f (t.resident h)).ret = none := by simpa [home] using state
      rw [home] at time
      have same : t.resident (Function.update h k (f (h k)).ret) = t.resident h :=
        t.resident_congr (fun u hu => Function.update_of_ne (fun (e : u = k) => diff (e ▸ hu)) ..)
      simpa only [Layout.resident,edit,empty,Layout.canonical,TimeM.ret_bind,TimeM.ret_pure,home,
        Option.none_or,Option.map_some,Option.elim_some,Function.update_self,same,Layout.depth,
        Nat.mul_add,Nat.mul_one] using And.intro (rfl : Resident.slot (f (h k)).ret (t.resident h) = _)
          (show (edit I f (t.resident h)).time+(f (h k)).time+2 ≤ 3*(1+t.depth)+1+(f (h k)).time by
            simp only [Option.elim_none] at time; omega)
    | some u =>
      have member := t.home_mem I home
      have ne : k ≠ u := fun e => diff (e ▸ member)
      simp only [home,Option.map_some] at state
      simp only [home,Option.elim_some] at time
      simp only [Layout.resident,edit,state,Layout.canonical,TimeM.ret_bind,TimeM.ret_pure,home,
        Option.some_or,Option.map_some,Option.elim_some,Function.update_of_ne ne,Layout.depth]
      exact ⟨trivial,by omega⟩
  | cut k l r il ir =>
    obtain ⟨ld,rd,dis⟩ := List.nodup_append.mp unique
    have ⟨left,lt⟩ := il ld
    have ⟨right,rt⟩ := ir rd
    have LL (u) (hu : u ∈ l.names) : r.resident (Function.update h u (f (h u)).ret) = r.resident h :=
      r.resident_congr (fun v hv => Function.update_of_ne ((dis u hu v hv).symm) ..)
    have RR (u) (hu : u ∈ r.names) : l.resident (Function.update h u (f (h u)).ret) = l.resident h :=
      l.resident_congr (fun v hv => Function.update_of_ne (dis v hv u hu) ..)
    by_cases cl : I.hi < k
    · simp only [Layout.canonical,Layout.resident,edit,cl,ite_true,TimeM.ret_bind,Layout.depth]
      cases home : (l.canonical I).ret with
      | none => simp only [home,Option.map_none,Option.elim_none] at left lt; simp [left]; omega
      | some u =>
        simp only [home,Option.map_some,Option.elim_some] at left lt
        simp only [left,Option.map_some,Option.elim_some,LL _ (l.home_mem I home)]
        exact ⟨trivial,by omega⟩
    · by_cases cr : (k : EReal) < I.lo
      · simp only [Layout.canonical,Layout.resident,edit,cl,cr,ite_false,ite_true,TimeM.ret_bind,Layout.depth]
        cases home : (r.canonical I).ret with
        | none => simp only [home,Option.map_none,Option.elim_none] at right rt; simp [right]; omega
        | some u =>
          simp only [home,Option.map_some,Option.elim_some] at right rt
          simp only [right,Option.map_some,Option.elim_some,RR _ (r.home_mem I home)]
          exact ⟨trivial,by omega⟩
      · simp [edit,Layout.resident,Layout.canonical,cl,cr,Layout.depth]; omega

end Resident
end DCH.IntervalTree
