module

public import DCH.Unified.Merger.TaggedBridgeSearch.Storage
public import DCH.Unified.Merger.MergerReplace.SearchRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open MergerReplace.Search (front atAddr model node)

namespace Build
abbrev Machine := Store 16 10
abbrev Row := Fin 10 → Word

/-- DirectLinks locator field 1 advances the lane, field 2 names the cached point. -/
def Source (h : Rows 10) : List ℕ → List TaggedPoint → Prop
  | [], [] => True
  | l::ls, p::ps =>
    (∃ r c, h.lookup l = some r ∧ r 1 = front ls ∧ r 2 = .ptr c ∧ TaggedPointRow h c p) ∧
      Source h ls ps
  | _, _ => False

def blank : Row := fun _ => .nil

def row (p : TaggedPoint) (l : ℕ) (prev next : Word) : Row :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update blank 0 (.scalar p.pt.1)) 1 (.scalar p.pt.2))
      2 (.scalar p.tag.code)) 3 prev) 4 next) 7 (.ptr l)

def Path (g : Rows 10) : Word → List ℕ → List TaggedPoint → List ℕ → Prop
  | _, [], [], [] => True
  | prev, l::ls, p::ps, i::is =>
    g.lookup i = some (row p l prev (front is)) ∧ Path g (.ptr i) ls ps is
  | _, _, _, _ => False

variable {h g : Rows 10} {ls ads : List ℕ} {xs : List TaggedPoint} {prev : Word}

theorem Source.insert (src : Source h ls xs) {i : ℕ} (free : i ∉ h) (v : Row) :
    Source (h.insert i v) ls xs := by
  have keep {j r} (lk : h.lookup j = some r) : (h.insert i v).lookup j = some r :=
    (Finmap.lookup_insert_of_ne _ (show j ≠ i from fun e =>
      free (e ▸ Finmap.mem_of_lookup_eq_some lk))).trans lk
  induction ls generalizing xs with
  | nil => cases xs <;> exact src
  | cons l ls ih =>
    cases xs with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨⟨r,c,lk,nxt,pt,w,rd,coord⟩,tail⟩ := src
      exact ⟨⟨r,c,keep lk,nxt,pt,w,keep rd,coord⟩,ih tail⟩

theorem Path.insert (path : Path g prev ls xs ads) {i : ℕ} (free : i ∉ g) (v : Row) :
    Path (g.insert i v) prev ls xs ads := by
  induction ls generalizing xs ads prev with
  | nil => cases xs <;> cases ads <;> exact path
  | cons l ls ih =>
    cases xs <;> cases ads <;> try contradiction
    rename_i p ps j js
    obtain ⟨lk,tail⟩ := path
    exact ⟨(Finmap.lookup_insert_of_ne _ (show j ≠ i from fun e =>
      free (e ▸ Finmap.mem_of_lookup_eq_some lk))).trans lk,ih tail⟩

theorem Path.read (path : Path g prev ls xs ads) (len : ads.length = xs.length)
    (i : ℕ) (hi : i < xs.length) :
    g.lookup (atAddr ads i) = some (row (node xs i) (atAddr ls i)
      (if i = 0 then prev else .ptr (atAddr ads (i-1)))
      (if i+1 = xs.length then .nil else .ptr (atAddr ads (i+1)))) := by
  induction xs generalizing i ads ls prev with
  | nil => simp at hi
  | cons p ps ih =>
    cases ls <;> cases ads <;> try contradiction
    rename_i l ls j js
    obtain ⟨lk,tail⟩ := path
    have eq := Nat.succ.inj len
    cases i with
    | zero => cases js <;> simp [← eq,node,atAddr] <;> exact lk
    | succ i =>
      have rd := ih tail eq i (Nat.lt_of_succ_lt_succ hi)
      cases i <;> simpa [node,atAddr,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,eq_comm] using rd

theorem Path.stored (path : Path g .nil ls xs ads) (len : ads.length = xs.length)
    (nd : ads.Nodup) :
    PtrChainTagged g (atAddr ads) (fun i => .ptr (atAddr ls i)) ⟨model xs,fun _ _ => none⟩ := by
  refine ⟨⟨?_,fun _ _ => rfl,fun _ _ => rfl,by simp⟩,?_⟩
  · intro i hi j hj eq
    change i < xs.length at hi
    change j < xs.length at hj
    rw [← len] at hi hj
    simp only [atAddr,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at eq
    exact nd.getElem_inj_iff.mp eq
  intro i hi
  rw [path.read len i hi]
  congr 1
  funext f
  fin_cases f <;> simp +decide [row,blank,taggedRow,ptrRow,model,linkWord]
  rfl

end Build

end DCH.Unified.Merger.TaggedBridgeSearch
