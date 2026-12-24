module

public import DCH.Unified.Bootstrap.Functor.Collect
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


variable {p : Point} {s : Mem J S}

def eraseSrc (J : PhysJoinDelete M) (S : PhysSecondary hp X) (i : Fin (CatalogRegs J)) :
    Option (Fin (Regs J S)) :=
  if i = frontBank J 0 then some (saved J S 4)
  else if i = frontBank J 1 then some (ticketMap J S 18)
  else if i = frontBank J 2 then some (saved J S 5)
  else if i = lowReg J (editBank J 3) then some (saved J S 14)
  else none

theorem eraseSrc_small (J : PhysJoinDelete M) (S : PhysSecondary hp X) (i k)
    (src : eraseSrc J S i = some k) : SmallReg J S k := by
  unfold eraseSrc at src
  split_ifs at src <;> cases src <;> first | exact saved_small _ | exact ticket_small _

def eraseCall (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  invoke (by unfold CatalogRegs UpdateRegs AddRegs RankRegs PairRegs; omega)
    (eraseSrc J S) (primaryErase12 J)

theorem erase_ports (bank : ∀ k : Fin 16, 4 ≤ k.val → s.reg (saved J S k) = x.bank k)
    (addr : s.reg (ticketMap J S 18) = .ptr (x.dir.tkAddr (u.book.tag p))) :
    let z := callStore s (eraseSrc J S)
    z.reg (frontBank J 0) = .ptr x.layout.header ∧
    z.reg (frontBank J 1) = .ptr (x.dir.tkAddr (u.book.tag p)) ∧
    z.reg (frontBank J 2) = .ptr x.layout.anchor ∧
    z.base.reg (editBank J 3) = .scalar (rankBudget j) ∧
    ∀ i, z.base.reg (bankReg J i) = .nil := by
  have diff {i k : Fin 8} (h : i ≠ k) : frontBank J i ≠ frontBank J k := (frontBank J).injective.ne h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [callStore, eraseSrc, ite_true, wordOf, bank 4 (by decide)]; rfl
  · simp only [callStore, eraseSrc, ite_false, (diff (by decide : (1 : Fin 8) ≠ 0)),
      ite_true, wordOf, addr]
  · simp only [callStore, eraseSrc, ite_false, (diff (by decide : (2 : Fin 8) ≠ 0)),
      ite_false, (diff (by decide : (2 : Fin 8) ≠ 1)), ite_true, wordOf, bank 5 (by decide)]; rfl
  · change wordOf s.reg (eraseSrc J S (lowReg J (editBank J 3))) = _
    simp only [eraseSrc, low_ne_front, ite_false, ite_true, wordOf, bank 14 (by decide)]; rfl
  · intro i
    change wordOf s.reg (eraseSrc J S (lowReg J (bankReg J i))) = _
    have ne : lowReg J (bankReg J i) ≠ lowReg J (editBank J 3) :=
      fun e => bank_ne_edit J i 3 (Fin.ext (congrArg (fun x : Fin (CatalogRegs J) => x.val) e))
    simp [eraseSrc, ne, wordOf]

def runSrc (J : PhysJoinDelete M) (S : PhysSecondary hp X) (i : Fin (RunRegs S)) :
    Option (Fin (Regs J S)) :=
  if i = PolyNav.port S 0 then some (low J S (rX 2))
  else if i = PolyNav.port S 4 then some (saved J S 13)
  else if i = PolyNav.port S 5 then some (saved J S 10)
  else if i = PolyNav.port S 6 then some (saved J S 7)
  else if i = PolyNav.port S 7 then some (saved J S 9)
  else if i = PolyNav.port S 9 then some (low J S (rY 2))
  else none

theorem runSrc_small (J : PhysJoinDelete M) (S : PhysSecondary hp X) (i k)
    (src : runSrc J S i = some k) : SmallReg J S k := by
  unfold runSrc at src
  split_ifs at src <;> cases src <;> exact low_small _

def replayCall (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Code J S :=
  invoke (Nat.le_add_left _ _) (runSrc J S) (replay S)

theorem run_ports {desk : EditStore} {i : ℕ} {a : RunImage S}
    (first : s.reg (low J S (rX 2)) = desk.reg 45)
    (pool : s.reg (low J S (rY 2)) = desk.reg 5)
    (degree : s.reg (saved J S 13) = .scalar (degree j))
    (pin : s.reg (saved J S 10) = .ptr i)
    (nodes : s.reg (saved J S 7) = a.l.nodes) (root : s.reg (saved J S 9) = a.l.root) :
    RunArgs a j i desk (callStore s (runSrc J S)) := by
  constructor <;> simp [callStore, runSrc, wordOf, PolyNav.port, Fin.ext_iff, degree, pin, nodes, root] <;> assumption

end DCH.Unified.Bootstrap.Functor
