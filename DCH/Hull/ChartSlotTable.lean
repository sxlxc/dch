module

public import DCH.Hull.ChartSlotList
public import DCH.Kinetic.EmptyEpoch
import Mathlib.Tactic

/-! A serial number names a route in the order used by the empty
epoch. It is a label only, never an address. A real pointer names
the row once the slot is issued. Unissued routes occupy no rows. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic Tournament
open scoped Classical

variable {h j : ℕ}

def serial (r : Route h) := (routes h).idxOf r

theorem serial_inj : Function.Injective (serial (h:=h)) :=
  fun r _ eq => (List.idxOf_inj (route_mem r)).mp eq

theorem serial_lt (r : Route h) : serial r < 2^h :=
  (List.idxOf_lt_length_iff.mpr (route_mem r)).trans_eq (routes_len h)

theorem issue_eq {n : ℕ} {r : Route h} {rs : List (Route h)}
    (next : (routes h).drop n=r::rs) :
    serial r=n ∧ (routes h).drop (n+1)=rs := by
  have pos : n < (routes h).length := by
    have size := congrArg List.length next
    simp at size;omega
  have split := List.drop_eq_getElem_cons pos
  rw [next] at split
  obtain ⟨eq,tail⟩ := List.cons.inj split
  rw [eq]
  exact ⟨(routes_nd h).idxOf_getElem _ pos,tail.symm⟩

structure Table (h : ℕ) where
  addr : Route h → ℕ
  next : ℕ

namespace Table
variable {d e : Table h} {m k : Rows 6} {xs : List (Route h)}

def Known (d : Table h) (r : Route h) := serial r < d.next

def All (d : Table h) (xs : List (Route h)) := ∀ r∈xs,d.Known r

def Rest (d : Table h) (xs : List (Route h)) := xs++(routes h).drop d.next

structure Valid (d : Table h) (m : Rows 6) : Prop where
  bound : d.next≤2^h
  read : ∀ r,d.Known r → ∃row,m.lookup (d.addr r)=some row ∧ row 1=.scalar (serial r)

theorem Valid.inj (ok : d.Valid m) : Set.InjOn d.addr {r | d.Known r} := by
  intro r hr t ht eq
  obtain ⟨a,ra,x⟩ := ok.read r hr
  obtain ⟨b,rb,y⟩ := ok.read t ht
  rw [eq,rb] at ra
  cases Option.some.inj ra
  exact serial_inj (Nat.cast_injective (Word.scalar.inj (x.symm.trans y)))

theorem Valid.nodup (ok : d.Valid m) (used : d.All xs) (nd : xs.Nodup) :
    (xs.map d.addr).Nodup := nd.map_on (fun _ ha _ hb eq => ok.inj (used _ ha) (used _ hb) eq)

theorem Valid.mem (ok : d.Valid m) {r : Route h} (used : d.Known r) : d.addr r∈m :=
  let ⟨_,rd,_⟩ := ok.read _ used
  Finmap.mem_of_lookup_eq_some rd

def empty (h : ℕ) : Table h := ⟨fun _ => 0,0⟩

theorem empty_valid (m : Rows 6) (h : ℕ) : (empty h).Valid m :=
  ⟨Nat.zero_le _,fun _ hit => False.elim (Nat.not_lt_zero _ hit)⟩

def extend (d : Table h) (r : Route h) (i : ℕ) : Table h :=
  ⟨Function.update d.addr r i,d.next+1⟩

structure Extends (d e : Table h) : Prop where
  lower : d.next≤e.next
  upper : e.next≤d.next+1
  held : ∀ r,d.Known r → e.addr r=d.addr r

theorem Extends.known (more : d.Extends e) {r : Route h} (reg : d.Known r) :
    e.Known r := lt_of_lt_of_le reg more.lower

theorem Extends.all (more : d.Extends e) (reg : d.All xs) :
    e.All xs := fun _ mem => more.known (reg _ mem)

theorem Extends.refl (d : Table h) : d.Extends d :=
  ⟨le_rfl,Nat.le_succ _,fun _ _ => rfl⟩

theorem extend_old {r : Route h} (hit : serial r=d.next) (i : ℕ) :
    d.Extends (d.extend r i) := by
  refine ⟨Nat.le_succ _,le_rfl,?_⟩
  intro t ht
  exact Function.update_of_ne (fun eq : t=r => (show serial t<d.next from ht).ne
    ((congrArg serial eq).trans hit)) ..

theorem Valid.extend (ok : d.Valid m) {r : Route h} (hit : serial r=d.next)
    {i : ℕ} (fresh : i∉m) {row : Row} (label_ : row 1=.scalar d.next) :
    (d.extend r i).Valid (m.insert i row) := by
  have cap := serial_lt r
  rw [hit] at cap
  refine ⟨cap,?_⟩
  intro t ht
  change serial t < d.next+1 at ht
  by_cases eq : t=r
  · subst t
    exact ⟨row,by dsimp only [Table.extend];rw [Function.update_self,Finmap.lookup_insert],by rw [hit,label_]⟩
  · have old : d.Known t := lt_of_le_of_ne (Nat.le_of_lt_succ ht)
      (fun e => eq (serial_inj (e.trans hit.symm)))
    obtain ⟨v,rd,mark⟩ := ok.read _ old
    have ne : d.addr t≠i := fun e => fresh (e ▸ ok.mem old)
    rw [(extend_old hit i).held t old]
    exact ⟨v,(Finmap.lookup_insert_of_ne _ ne).trans rd,mark⟩

/-- A slot has one row. The allocated rows are in bijection with
the issued prefix, independent of the number of times each is reused. -/
def cells (d : Table h) := (((routes h).take d.next).map d.addr).toFinset

theorem Valid.space (ok : d.Valid m) : d.cells.card=d.next ∧ d.cells⊆m.keys := by
  have all_ : d.All ((routes h).take d.next) := by
    intro r mem
    have low := ((List.take_prefix d.next (routes h)).mem_iff_idxOf_lt_length r).mp mem
    exact low.trans_le (List.length_take_le ..)
  constructor
  · rw [cells,List.toFinset_card_of_nodup (ok.nodup all_ ((routes_nd h).take)),
      List.length_map,List.length_take,routes_len,min_eq_left ok.bound]
  · intro i hi
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact ok.mem (all_ _ hr)

theorem epoch_space {d : Table (epochHeight j)} (ok : d.Valid m) (big : 256≤j) :
    d.cells.card≤96*2^j := by
  rw [ok.space.1]
  exact ok.bound.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (epoch_storage big).2)

end Table
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
