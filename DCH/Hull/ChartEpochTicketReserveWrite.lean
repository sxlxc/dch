module

public import DCH.Hull.ChartEpochTicketReserveProgram
import Mathlib.Tactic

/-! Actions on the high end of a reserved address interval. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}

theorem Shape.write (old : Shape z a b h k) (f : Fin 6) (w : Word) (rd : h.lookup i=some r)
    (hit : k.lookup i=some v) (data : dataFields v=r) :
    Shape z a b (h.insert i (Function.update r f w)) (k.insert i (Function.update v (Fin.castAdd 2 f) w)) := by
  have alive := Finmap.mem_of_lookup_eq_some rd
  have ne6 : (6 : Fin 8)≠Fin.castAdd 2 f := by fin_cases f <;> decide
  have ne7 : (7 : Fin 8)≠Fin.castAdd 2 f := by fin_cases f <;> decide
  refine ⟨by rw [high_at _ _ alive];exact old.cap,old.low,old.bound,
    (high_at _ _ (Finmap.mem_of_lookup_eq_some hit) _).trans old.limit,?_,?_⟩
  · intro j x val
    by_cases eq : j=i
    · subst j;rw [Finmap.lookup_insert] at val;obtain rfl := Option.some.inj val
      refine ⟨_,Finmap.lookup_insert _,?_⟩
      funext q
      by_cases same : q=f
      · subst q;simp [dataFields]
      rw [←data,Function.update_of_ne same];exact Function.update_of_ne (Fin.castAdd_inj.not.mpr same) ..
    rw [Finmap.lookup_insert_of_ne _ eq] at val ⊢
    exact old.data j x val
  intro j l u
  obtain ⟨p,found,tag,link⟩ := old.links j l u
  by_cases eq : j=i
  · subst j;obtain rfl := Option.some.inj (found.symm.trans hit)
    exact ⟨_,Finmap.lookup_insert _,by simpa [marked,alive,ne7] using tag,
      (Function.update_of_ne ne6 ..).trans link⟩
  exact ⟨p,(Finmap.lookup_insert_of_ne _ eq).trans found,by simpa [marked,eq] using tag,link⟩

theorem View.put (old : View z a b s t) (r : Fin R) (w : Word) :
    View z a b (s.put r w) (t.put (port r) w) := by
  refine ⟨old.shape,?_,(Function.update_of_ne (port_ne r 0).symm ..).trans old.hi,
    (Function.update_of_ne (port_ne r 1).symm ..).trans old.free,
    (Function.update_of_ne (port_ne r 3).symm ..).trans old.nil_⟩
  intro j
  by_cases eq : j=r
  · subst j;simp [Store.put]
  have ne : port j≠port r := by simp [port,eq]
  simp [Store.put,Function.update_of_ne eq,Function.update_of_ne ne,old.ports]

theorem View.write (old : View z a b s t) (f : Fin 6) (w : Word) (rd : s.heap.lookup i=some r)
    (hit : t.heap.lookup i=some v) (data : dataFields v=r) :
    View z a b ⟨s.reg,s.heap.insert i (Function.update r f w)⟩
      ⟨t.reg,t.heap.insert i (Function.update v (Fin.castAdd 2 f) w)⟩ :=
  ⟨old.shape.write f w rd hit data,old.ports,old.hi,old.free,old.nil_⟩

end DCH.PointerMachine.Reserve
