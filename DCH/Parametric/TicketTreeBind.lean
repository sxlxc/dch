module

public import DCH.Parametric.TicketTreeUnique
import Mathlib.Tactic

/-! The pointer to the live insertion can change on reinsertion. It occupies
one field of its ticket and leaves the search keys and allocation chain intact. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


variable {h : ArenaRows} {s : Full} {d : Directory} {b : TicketBook} {i : ℕ} {row : Fin 6 → Word}

def Directory.bind (d : Directory) (i : ℕ) (w : Word) : Directory :=
  { d with owner := Function.update d.owner i w }

def patch (h : ArenaRows) (i : ℕ) (row : Fin 6 → Word) (w : Word) :=
  h.insert i (Function.update row 2 w)

theorem patch_keys (rd : h.lookup i=some row) (w : Word) :
    (patch h i row w).keys=h.keys := by
  have m := Finmap.mem_of_lookup_eq_some rd
  ext q
  simp only [patch,Finmap.mem_keys,Finmap.mem_insert]
  exact ⟨fun e => e.elim (fun eq => eq ▸ m) id,Or.inr⟩

theorem patch_meta (rd : h.lookup i=some row) (w : Word) :
    Arena.metadata (F:=4) (patch h i row w)=Arena.metadata h := by
  funext a
  by_cases eq : a=i
  · subst a
    have end_ : Arena.linkFields (F:=4) (Function.update row 2 w)=Arena.linkFields row := by
      funext j;fin_cases j <;> rfl
    simp [Arena.metadata,patch,rd,end_]
  · simp [Arena.metadata,patch,Finmap.lookup_insert_of_ne _ eq]

theorem At.bound (rep : At (Arena.project h) d b) (m : i∈d.ids) (rd : h.lookup i=some row)
    (w : Word) : At (Arena.project (patch h i row w)) (d.bind i w) b := by
  have same (j) (ne : j≠i) :
      (Arena.project (patch h i row w)).lookup j=(Arena.project (F:=4) h).lookup j := by
    rw [Arena.project_lookup,Arena.project_lookup,patch,Finmap.lookup_insert_of_ne _ ne]
  have rs : Records (Arena.project (patch h i row w)) (d.bind i w) := by
    intro j hj
    by_cases eq : j=i
    · subst j
      have read := rep.rows i m
      rw [Arena.project_lookup,rd,Option.map_some] at read
      have first : Arena.dataFields (F:=4) (Function.update row 2 w) =
          Function.update (Arena.dataFields row) 2 w := by
        funext a;fin_cases a <;> rfl
      rw [Arena.project_lookup,patch,Finmap.lookup_insert,Option.map_some,first,Option.some.inj read]
      apply congrArg some
      funext j
      fin_cases j <;> simp [Directory.row,Directory.bind,payload,Function.update]
    · rw [same _ eq,rep.rows j hj,Directory.row,Directory.row,Directory.bind]
      simp [Function.update_of_ne eq]
  refine ⟨⟨rep.index.stored.mono ?_,rep.index.separate,table_of_records rs,
    rep.index.references,rep.index.disjoint⟩,rep.model,rs,rep.count⟩
  exact fun j hj => same j (fun e => Finset.disjoint_left.mp rep.index.disjoint m (e ▸ hj))

theorem Local.bound (rep : Local h s d b) (m : i∈d.ids) (rd : h.lookup i=some row)
    (w : Word) (t : Full) (reg : t.reg=s.reg) :
    Local (patch h i row w) t (d.bind i w) b := by
  refine ⟨rep.model.bound m rd w,?_,?_⟩
  · unfold Numbers;rw [reg];exact rep.count
  · rw [reg];exact rep.root_

end DCH.Parametric.Outer.Catalog.TicketTree
