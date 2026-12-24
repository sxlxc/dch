module
public import DCH.Unified.Merger.DisjointCoreFront.Seek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.Guard
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Split)
open InitLane (Wide)
open FingerTree24Mut (Step)
open scoped Classical

def seed (east : Bool) : Fin 35 := if east then 6 else 4

def look (d : Bool) : List (Bool × Bool) → Step 35 10
  | [] => .clear 0
  | (east,back)::xs => .seq (.copy (seed east) 0) (.seq (seek d back 24)
      (.ifEq 0 8 (look d xs) .skip))

def routes := [(false,false),(false,true),(true,false),(true,true)]

variable {x : Data} {r j : ℕ} {h f : Heap} {v lo hi : Loc} {d b : Bool}
  {s t : Wide} {I : Inputs} {H : Finset Point} {u : Point → ℕ}

theorem Keep.seed_eq (same : Keep s t) (e : Bool) : t.reg (seed e) = s.reg (seed e) := by
  cases e <;> apply same.reg <;> decide

theorem look_exec (g : Graph x r h) (part : Split s.heap h f) (zero : s.reg 8 = .nil)
    (pivot : s.reg 22 = .ptr v.node) (valid : ∀ e, cursor x (s.reg (seed e)))
    (d : Bool) (xs : List (Bool × Bool)) :
    ∃ t, (look d xs).exec s = some t ∧ Keep s t ∧
      (found x v d (t.reg 0) ∨ (t.reg 0 = .nil ∧
        ∀ q ∈ xs, ¬reachable x v d q.2 (s.reg (seed q.1)) 24)) := by
  induction xs generalizing s with
  | nil => exact ⟨_,rfl,Keep.zero s .nil,.inr ⟨rfl,by simp⟩⟩
  | cons q xs ih =>
    obtain ⟨east,back⟩ := q
    let a := s.put 0 (s.reg (seed east))
    obtain ⟨y,go,save,result⟩ := seek_exec (s:=a) g part (valid east) zero pivot d back 24
    have same : Keep s y := (Keep.zero ..).trans save
    have nil := (same.reg 8 (by decide) (by decide) (by decide)).trans zero
    rw [look,Step.exec,Step.exec,Option.bind_some,Step.exec,go,Option.bind_some,Step.exec,nil]
    rcases result with hit|⟨no,miss⟩
    · have ne : y.reg 0 ≠ .nil := by obtain ⟨_,_,p,_⟩ := hit;simp [p]
      rw [ite_eq_right ne]
      exact ⟨y,rfl,same,.inl hit⟩
    rw [ite_eq_left no]
    obtain ⟨t,exec,keep,out⟩ := ih (s:=y) (by rw [same.heap];exact part) nil
      ((same.reg 22 (by decide) (by decide) (by decide)).trans pivot)
      (fun e => by rw [same.seed_eq];exact valid e)
    refine ⟨t,exec,same.trans keep,out.imp_right fun ⟨z,absent⟩ => ⟨z,?_⟩⟩
    intro q mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact miss
    rw [← same.seed_eq];exact absent q m

theorem seek_price (d back : Bool) (k : ℕ) :
    (seek d back k).cost = 9*k+1 ∧ (seek d back k).allocs = 0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [seek,test,Step.cost,Step.allocs,ih.1,ih.2]
    omega

theorem look_price (d : Bool) (xs : List (Bool × Bool)) :
    (look d xs).cost = 221*xs.length+1 ∧ (look d xs).allocs = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q xs ih =>
    obtain ⟨east,back⟩ := q
    obtain ⟨fee,alloc⟩ := seek_price d back 24
    simp only [look,Step.cost,Step.allocs,ih.1,ih.2,fee,alloc,List.length_cons]
    omega

theorem find_runs (g : Graph x r h) (l : Logical x I H u) (full : x.Anchored)
    (part : Split s.heap h f)
    (zero : s.reg 8 = .nil) (pivot : s.reg 22 = .ptr v.node)
    (west : s.reg 4 = optPtr lo.incident) (east : s.reg 6 = optPtr hi.incident)
    (idx : (x.lane b)[j]? = some v)
    (span : ∃ pre post, x.lane b = pre ++ lo :: v :: hi :: post) (d : Bool) :
    ∃ t, ((look d routes).toRoutine 8).Runs s t 885 s.size ∧ Keep s t ∧
      (found x v d (t.reg 0) ∨ (t.reg 0 = .nil ∧ ∀ i, x.jump b i d ≠ some j)) := by
  obtain ⟨pre,post,eq⟩ := span
  have valid : ∀ e, cursor x (s.reg (seed e)) := by
    intro e
    cases e
    · exact initial (indexed_at g l (inAll (b:=b) (by simp [eq])) west)
    exact initial (indexed_at g l (inAll (b:=b) (by simp [eq])) east)
  obtain ⟨t,exec,same,out⟩ := look_exec g part zero pivot valid d routes
  obtain ⟨price,alloc⟩ := look_price d routes
  have fee : (look d routes).cost ≤ 885 := by rw [price];decide
  refine ⟨t,(Step.sound _ 8 exec).1.mono fee (by rw [alloc,Nat.add_zero]),same,
    out.imp_right fun ⟨nil,miss⟩ => ⟨nil,?_⟩⟩
  intro i hit
  obtain ⟨z,m,o,n,_,_,near,_,dst⟩ := l.bypasses b i d j hit
  have point := Option.some.inj (dst.symm.trans idx)
  rw [point] at near
  have good : contact v d z := ⟨_,n,congrArg Loc.node point⟩
  have direct := near.resolve_right (by
    rintro ⟨empty,_⟩
    obtain ⟨side,is⟩ : ∃ b, z ∈ x.archive b :=
      (List.mem_append.mp m).elim (fun w => ⟨false,w⟩) (fun w => ⟨true,w⟩)
    obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp is
    obtain ⟨_,low,_⟩ := (g.resident side).rows a ha
    have anchored := full _ m _ List.mem_cons_self
    simp [empty _ low.1] at anchored)
  obtain ⟨back,one|two⟩ := direct pre post lo hi eq
  · exact miss (false,back) (by cases back <;> simp [routes]) ⟨z,m,good,by
      change SiteReach _ back z (s.reg 4) 24; rwa [west]⟩
  exact miss (true,back) (by cases back <;> simp [routes]) ⟨z,m,good,by
    change SiteReach _ back z (s.reg 6) 24; rwa [east]⟩

end DCH.Unified.Merger.DisjointCoreFront.Guard
