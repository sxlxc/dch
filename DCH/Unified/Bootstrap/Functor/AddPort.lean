module

public import DCH.Unified.Bootstrap.Functor.Invoke
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {p : Point} {t : Mem J S} {ts f : Rows 12} {dir : TicketState}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}

def addSrc (J : PhysJoinDelete M) (S : PhysSecondary hp X) (i : Fin (AddRegs J)) :
    Option (Fin (Regs J S)) :=
  if i = seedMap J (inputReg J 0) then some (ticketMap J S 18)
  else if i = edit J 3 then some (saved J S 14)
  else if i = ctl J 0 then some (saved J S 4)
  else if i = ctl J 1 then some (ticketMap J S 18)
  else if i = ctl J 2 then some (saved J S 5)
  else if i = ctl J 3 then some (saved J S 6)
  else if i = ctl J 9 then some (saved J S 13)
  else none

theorem addSrc_small (J : PhysJoinDelete M) (S : PhysSecondary hp X) (i k)
    (src : addSrc J S i = some k) : SmallReg J S k := by
  unfold addSrc at src
  split_ifs at src <;> cases src <;> first | exact saved_small _ | exact ticket_small _

def addCall (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  invoke (Nat.le_add_right _ _) (addSrc J S) (primaryAdd12 J)

theorem add_clean (s : Mem J S) (i : Fin J.regs) :
    let a := callStore s (addSrc J S)
    ((seedView J a).base (K := 48)).base.reg i = .nil ∨
    ((seedView J a).base (K := 48)).base.reg i = s.reg (ticketMap J S 18) := by
  change wordOf s.reg (addSrc J S (seedMap J (bankReg J i))) = .nil ∨
    wordOf s.reg (addSrc J S (seedMap J (bankReg J i))) = _
  unfold addSrc
  split_ifs <;> first | exact .inr rfl | exact .inl rfl |
    (simp [Fin.ext_iff, seedMap, bankReg, ctl, PrimaryCatalog.edit, rankBank, RankRegs, PairRegs] at *; omega)

theorem add_ports (J : PhysJoinDelete M) (S : PhysSecondary hp X) :
    addSrc J S (seedMap J (inputReg J 0)) = some (ticketMap J S 18) ∧
    addSrc J S (edit J 3) = some (saved J S 14) ∧
    addSrc J S (ctl J 0) = some (saved J S 4) ∧
    addSrc J S (ctl J 1) = some (ticketMap J S 18) ∧
    addSrc J S (ctl J 2) = some (saved J S 5) ∧
    addSrc J S (ctl J 3) = some (saved J S 6) ∧
    addSrc J S (ctl J 9) = some (saved J S 13) := by
  simp [addSrc, seedMap, inputReg, PrimaryCatalog.port, PrimaryCatalog.edit, ctl, rankBank, RankRegs,
    PairRegs, Fin.ext_iff]

theorem Issued.input (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (loc : Located u x p dir site)
    (heap : t.heap = ts ∪ (x.rest ∪ (x.prim ∪ f)))
    (sep : ts.Disjoint (x.rest ∪ (x.prim ∪ f))) (rf : x.rest.Disjoint f)
    (pf : x.prim.Disjoint f)
    (bank : ∀ k : Fin 16, 4 ≤ k.val → t.reg (saved J S k) = x.bank k) :
    AddInput (callStore t (addSrc J S)) t x ts f site := by
  obtain ⟨arg, width, hd, tk, anc, last, deg⟩ := add_ports J S
  have extra := (rows_disjoint_union_left.mp ok.apart).2
  rw [ok.primary.heap] at pf extra sep heap
  obtain ⟨ofr, mf⟩ := rows_disjoint_union_left.mp pf
  obtain ⟨ro, rm⟩ := rows_disjoint_union_right.mp extra
  refine ⟨?_, ?_, rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ok.primary.separate,
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm rm, mf⟩⟩,
    rows_disjoint_union_right.mpr ⟨rows_disjoint_comm ro, ofr⟩, rf, add_clean t, ?_, ?_, ?_⟩
  · change t.heap = _
    rw [heap, rows_union_assoc, swap_left ro, swap_left rm, swap_left ok.primary.separate]
  · simp only [rows_disjoint_union_right] at sep ⊢
    exact ⟨sep.2.1.2, sep.2.1.1, sep.1, sep.2.2⟩
  · simpa only [callStore, arg, wordOf] using iss.addr
  · simp only [callStore, width, wordOf, bank 14 (by decide)]; rfl
  · constructor <;> simp only [callStore, hd, tk, anc, last, deg, wordOf, bank 4 (by decide),
      bank 5 (by decide), bank 6 (by decide), bank 13 (by decide), loc.header, loc.anchor, iss.addr]
    · rfl
    · rfl
    · exact loc.last
    · rfl

end DCH.Unified.Bootstrap.Functor
