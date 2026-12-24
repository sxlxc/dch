module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Heap

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Row Split)
open scoped Classical

/-- A null-terminated chain whose entries supply all fields except the link. -/
def Tape (h : Heap) (field : Fin 10) : List (ℕ × Row) → Prop
  | [] => True
  | (i,r)::rs => h.lookup i = some (Function.update r field (front (rs.map Prod.fst))) ∧ Tape h field rs

theorem Tape.read {h : Heap} {f : Fin 10} {rs : List (ℕ × Row)} (t : Tape h f rs)
    {i : ℕ} (m : i ∈ rs.map Prod.fst) : i ∈ h := by
  induction rs with
  | nil => simp at m
  | cons r rs ih =>
    rcases List.mem_cons.mp m with eq|m
    · rw [eq]; exact Finmap.mem_of_lookup_eq_some t.1
    exact ih t.2 m

theorem Tape.move {h g : Heap} {f : Fin 10} {rs : List (ℕ × Row)} (t : Tape h f rs)
    (same : ∀ i ∈ rs.map Prod.fst, g.lookup i = h.lookup i) : Tape g f rs := by
  induction rs with
  | nil => trivial
  | cons r rs ih => exact ⟨(same _ List.mem_cons_self).trans t.1,
      ih t.2 (fun _ m => same _ (.tail _ m))⟩

theorem Tape.append {h g : Heap} {f : Fin 10} {rs : List (ℕ × Row)} {z : ℕ × Row}
    (t : Tape h f rs) (nd : (rs.map Prod.fst).Nodup) (fresh : z.1 ∉ rs.map Prod.fst)
    (same : ∀ i ∈ rs.map Prod.fst, g.lookup i = h.lookup i)
    (row : g.lookup z.1 = some (Function.update z.2 f .nil)) :
    Tape (updField g (rs.map Prod.fst).getLast? f (.ptr z.1)) f (rs ++ [z]) := by
  induction rs with
  | nil => exact ⟨row,trivial⟩
  | cons r rs ih =>
    cases rs with
    | nil =>
      have lk := (same _ List.mem_cons_self).trans t.1
      change Tape (updField g (some r.1) f (.ptr z.1)) f [r,z]
      rw [show updField g (some r.1) f (.ptr z.1) =
        g.insert r.1 (Function.update r.2 f (.ptr z.1)) by
          simp [updField,lk,front,Function.update_idem]]
      exact ⟨Finmap.lookup_insert _,(Finmap.lookup_insert_of_ne _ (fun eq =>
        fresh (List.mem_cons.mpr (.inl eq)))).trans row,trivial⟩
    | cons p ps =>
      have tail := ih t.2 (List.nodup_cons.mp nd).2 (fun m => fresh (.tail _ m))
        (fun _ m => same _ (.tail _ m))
      have off : (List.map Prod.fst (p::ps)).getLast? ≠ some r.1 := by
        intro e
        exact (List.nodup_cons.mp nd).1 (List.mem_of_getLast? e)
      exact ⟨(updField_lookup_ne _ _ off).trans ((same _ List.mem_cons_self).trans t.1),tail⟩

theorem tapeLast {xs : List ℕ} {i : ℕ} (m : i ∈ xs.getLast?) : i ∈ xs :=
  List.mem_of_getLast? (Option.mem_def.mp m)

theorem update_nil (r : Row) (f : Fin 10) (e : r f = .nil) :
    Function.update r f .nil = r := by rw [← e,Function.update_eq_self]

theorem append_regs (s : WireStore) (regs : List ℕ) (i : ℕ) {head tail : Fin 24} {f : Fin 10}
    (h : s.reg head = front regs) (eq : head ≠ tail) :
    (appendResult s head tail f regs.getLast? (.ptr i)).reg head = front (regs++[i]) ∧
    (appendResult s head tail f regs.getLast? (.ptr i)).reg tail = .ptr i := by
  cases regs with
  | nil => simp [appendResult,Store.put,eq,front,optPtr]
  | cons a as =>
    have live : ((a::as).getLast?).isNone = false := by
      cases e : (a::as).getLast? <;> simp_all
    simp [appendResult,Store.put,eq,front,live,h]

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
