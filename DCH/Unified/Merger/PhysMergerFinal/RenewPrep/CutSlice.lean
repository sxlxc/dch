module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Cells

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro Code Split)
open FingerTree24Mut (Step)
open DisjointCore DisjointCoreBack SymbolicCreate
open DisjointCoreCreate

def cutFront (cs : List Cut) := front (cs.map Cut.addr)
def cutLast (cs : List Cut) (pre : Option ℕ) := (cs.map Cut.addr).getLast?.or pre
def cutStart (cs : List Cut) (post : Option ℕ) := if cs.isEmpty then optPtr post else cutFront cs

/-- A slice carries the two exterior links in the live rows. Its rows
are owned separately because the slab destructor consumes them. -/
def CutSlice (b : Heap) (post : Option ℕ) (pre : Option ℕ) : List Cut → Prop
  | [] => True
  | c::cs =>
    b.lookup c.addr = some (cutRow c (optPtr pre) (cutStart cs post)) ∧
    Word.ptr c.addr ≠ optPtr post ∧ CutSlice b post (some c.addr) cs

theorem CutSlice.linked {b : Heap} {post pre : Option ℕ} {cs : List Cut}
    (a : CutSlice b post pre cs) (nd : (cs.map Cut.addr).Nodup) :
    Cuts.linked (updField b (cs.map Cut.addr).getLast? 2 .nil) cs (optPtr pre) := by
  induction cs generalizing pre with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨rd,_,tail⟩ := a
    obtain ⟨fr,uniq⟩ := List.nodup_cons.mp nd
    cases cs with
    | nil =>
      refine ⟨?_,trivial⟩
      exact (updField_lookup_self 2 .nil rd).trans (by congr 1; ext i; fin_cases i <;> rfl)
    | cons d ds =>
      have last : ((c::d::ds).map Cut.addr).getLast? = ((d::ds).map Cut.addr).getLast? := by
        simp [List.getLast?_eq_some_getLast]
      rw [last]
      refine ⟨(updField_lookup_ne 2 .nil ?_).trans rd,?_⟩
      · intro e
        exact fr (List.mem_of_getLast? e)
      exact ih (pre:=some c.addr) tail uniq

theorem CutSlice.tidy {b : Heap} {post pre : Option ℕ} {cs : List Cut}
    (a : CutSlice b post pre cs) (nd : (cs.map Cut.addr).Nodup) :
    Cuts.linked (updField (updField b ((cs.map Cut.addr).getLast?) 2 .nil)
      ((cs.map Cut.addr).head?) 7 .nil) cs := by
  have links := a.linked nd
  cases cs with
  | nil => trivial
  | cons c cs =>
    obtain ⟨rd,rest⟩ := links
    have fr := (List.nodup_cons.mp nd).1
    refine ⟨(updField_lookup_self 7 .nil rd).trans (by congr 1; ext i; fin_cases i <;> rfl),
      rest.move ?_⟩
    intro d m
    exact updField_lookup_ne 7 .nil (fun e => fr (Option.some.inj e ▸ List.mem_map_of_mem m))

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
