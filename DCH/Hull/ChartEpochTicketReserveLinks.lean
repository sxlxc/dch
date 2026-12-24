module

public import DCH.Hull.ChartEpochTicketReserveShape
import Mathlib.Tactic

/-! Actions on the high end of a reserved address interval. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}

def made (a : ℕ) : Row := ![.nil,.nil,.nil,.nil,.nil,.nil,.ptr (a-1),.ptr a]

theorem Shape.issue (old : Shape z a b h k) :
    Shape z (a+1) (max (a+1) b) (h.insert a (fun _ => .nil)) (k.insert a (made a)) := by
  have low := old.low
  have le := old.bound
  have cap := old.cap
  refine ⟨by rw [high_insert];omega,by omega,le_max_left ..,
    by rw [high_insert,old.limit],?_,?_⟩
  · intro i r rd
    by_cases eq : i=a
    · subst i;rw [Finmap.lookup_insert] at rd
      obtain rfl := Option.some.inj rd
      refine ⟨made a,Finmap.lookup_insert _,?_⟩
      funext j;fin_cases j <;> rfl
    rw [Finmap.lookup_insert_of_ne _ eq] at rd ⊢
    exact old.data i r rd
  intro i hi lo
  by_cases eq : i=a
  · subst i
    exact ⟨made a,Finmap.lookup_insert _,by simp [made,marked],by simp [made,low.ne']⟩
  obtain ⟨r,rd,tag,link⟩ := old.links i hi (by omega)
  refine ⟨r,(Finmap.lookup_insert_of_ne _ eq).trans rd,?_,?_⟩
  · simpa [marked,eq] using tag
  rw [link]
  unfold nextFree
  split_ifs <;> first | rfl | omega

theorem Shape.retire (old : Shape z a b h k)
    (rd : k.lookup i=some v) :
    Shape z a b (h.erase i) (k.insert i (Function.update v 7 .nil)) := by
  refine ⟨?_,old.low,old.bound,(high_at _ _ (Finmap.mem_of_lookup_eq_some rd) _).trans old.limit,?_,?_⟩
  · apply Finset.sup_le
    intro j m
    exact (lt (Finmap.mem_erase.mp m).2).trans_le old.cap
  · intro j r hit
    have ne := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some hit)).1
    rw [Finmap.lookup_insert_of_ne _ ne]
    rw [Finmap.lookup_erase_ne ne] at hit
    exact old.data j r hit
  intro j hi lo
  obtain ⟨r,hit,tag,link⟩ := old.links j hi lo
  by_cases eq : j=i
  · subst j
    obtain rfl := Option.some.inj (hit.symm.trans rd)
    exact ⟨_,Finmap.lookup_insert _,by simp [marked],link⟩
  exact ⟨r,(Finmap.lookup_insert_of_ne _ eq).trans hit,by simpa [marked,eq] using tag,link⟩

theorem Shape.pull (old : Shape z (a+1) b h k) (floor : z<high h) (gap : high h≤a)
    (rd : k.lookup a=some v) :
    Shape z a b h (k.insert a (Function.update v 6 (nextFree (a+1) b))) := by
  have bound := old.bound
  refine ⟨gap,by omega,by omega,(high_at _ _ (Finmap.mem_of_lookup_eq_some rd) _).trans old.limit,?_,?_⟩
  · intro j r hit
    have low := lt (Finmap.mem_of_lookup_eq_some hit)
    rw [Finmap.lookup_insert_of_ne _ (by omega : j≠a)]
    exact old.data j r hit
  intro j hi lo
  obtain ⟨r,hit,tag,link⟩ := old.links j hi lo
  by_cases eq : j=a
  · subst j
    obtain rfl := Option.some.inj (hit.symm.trans rd)
    exact ⟨_,Finmap.lookup_insert _,tag,by simp [show a≠z by omega]⟩
  refine ⟨r,(Finmap.lookup_insert_of_ne _ eq).trans hit,tag,?_⟩
  rw [link]
  split_ifs <;> first | rfl | omega

end DCH.PointerMachine.Reserve
