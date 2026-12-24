module
public import DCH.Unified.Merger.DisjointCore.Draft
public import DCH.Unified.Merger.MergerInit.Tests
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

abbrev ids (xs : List Loc) := xs.map Loc.addr

/-- Use the initially vacant hull link as an intrusive stack. -/
def wire (j : Fin 10) (h : Heap) : List Loc → Heap
  | [] => h
  | v::vs => updField (wire j h vs) (some v.addr) j (first vs)

variable {h : Heap} {xs : List Loc} {j : Fin 10} {i : ℕ} {v : Loc} {r : Row}

@[simp] theorem wire_keys (j : Fin 10) (h : Heap) (xs : List Loc) :
    (wire j h xs).keys = h.keys := by
  induction xs <;> simp [wire, *]

theorem outside (m : i ∉ ids xs) : (wire j h xs).lookup i = h.lookup i := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨e,n⟩ := not_or.mp (mt List.mem_cons.mpr m)
    rw [wire,updField_lookup_ne _ _ (by simpa using Ne.symm e),ih n]

theorem wire_cons (lk : h.lookup v.addr = some r) (n : v.addr ∉ ids xs) :
    wire j h (v::xs) = (wire j h xs).insert v.addr (Function.update r j (first xs)) := by
  simp only [wire,updField,outside n,lk]

theorem top_read (lk : h.lookup v.addr = some r) (n : v.addr ∉ ids xs) :
    (wire j h (v::xs)).lookup v.addr = some (Function.update r j (first xs)) := by
  rw [wire_cons lk n,Finmap.lookup_insert]

theorem restore (lk : h.lookup v.addr = some r) (n : v.addr ∉ ids xs) :
    (wire j h (v::xs)).insert v.addr r = wire j h xs := by
  apply Finmap.ext_lookup
  intro a
  by_cases e : a = v.addr
  · subst a;rw [Finmap.lookup_insert,outside n,lk]
  rw [wire_cons lk n,Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _ e]

theorem wire_insert (n : i ∉ ids xs) :
    wire j (h.insert i r) xs = (wire j h xs).insert i r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨e,no⟩ := not_or.mp (mt List.mem_cons.mpr n)
    rw [wire,ih no,wire]
    simp only [updField,Finmap.lookup_insert_of_ne _ (Ne.symm e)]
    cases (wire j h xs).lookup x.addr with
    | none => rfl
    | some => exact Finmap.insert_insert_of_ne _ e

structure Ready (h : Heap) (v : Loc) : Prop where
  row : ∃ r, h.lookup v.addr = some r ∧ r 2 = .ptr v.cache ∧ r 9 = .nil
  cache : h.lookup v.cache = some (cacheRow v)

def Stream (h : Heap) : List Loc → Prop
  | [] => True
  | a::as => Ready h a ∧ (∃ r, h.lookup a.addr = some r ∧ r 1 = first as) ∧ Stream h as

theorem Stream.ready (st : Stream h xs) : ∀ a ∈ xs, Ready h a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro a m
    rcases List.mem_cons.mp m with rfl|p
    · exact st.1
    exact ih st.2.2 _ p

theorem Ready.cache_out (ok : ∀ a ∈ xs, Ready h a) (hv : Ready h v) :
    v.cache ∉ ids xs := by
  intro m
  obtain ⟨a,ma,e⟩ := List.mem_map.mp m
  obtain ⟨r,lk,eq,_⟩ := (ok a ma).row
  rw [e,hv.cache] at lk
  rw [← Option.some.inj lk] at eq
  contradiction

theorem Ready.test {s : Mem} {a : R} (hv : Ready h v) (p : s.reg a = .ptr v.cache)
    (lk : s.heap.lookup v.cache = h.lookup v.cache) : point s.heap (s.reg a) v.point :=
  ⟨_,p,(cache_compatible (lk.trans hv.cache)).2.1⟩

end DCH.Unified.Merger.DisjointCoreCreate
